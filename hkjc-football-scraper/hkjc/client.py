"""Low-level GraphQL transport for the HKJC public betting-info endpoint."""
import gzip
import json
import time
import urllib.error
import urllib.request

ENDPOINT = "https://info.cld.hkjc.com/graphql/base/"

HEADERS = {
    "Content-Type": "application/json",
    "Origin": "https://bet.hkjc.com",
    "Referer": "https://bet.hkjc.com/",
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
        "(KHTML, like Gecko) Chrome/140.0.0.0 Safari/537.36"
    ),
}


class HKJCError(RuntimeError):
    """The endpoint returned a GraphQL-level error."""


class WhitelistError(HKJCError):
    """Query text no longer matches the server whitelist.

    HKJC redeployed their frontend; run tools/refresh_queries.py.
    """


class HKJCClient:
    def __init__(self, min_interval=0.5, timeout=30, retries=3):
        self.min_interval = min_interval
        self.timeout = timeout
        self.retries = retries
        self._last_request = 0.0

    def gql(self, query, variables=None):
        """POST one GraphQL request; returns the `data` object."""
        wait = self.min_interval - (time.monotonic() - self._last_request)
        if wait > 0:
            time.sleep(wait)

        payload = json.dumps({"query": query, "variables": variables or {}}).encode()
        last_exc = None
        for attempt in range(self.retries):
            self._last_request = time.monotonic()
            try:
                req = urllib.request.Request(ENDPOINT, data=payload, headers=HEADERS)
                with urllib.request.urlopen(req, timeout=self.timeout) as r:
                    body = r.read()
                break
            except (urllib.error.URLError, TimeoutError) as exc:
                last_exc = exc
                time.sleep(1.5 * (attempt + 1))
        else:
            raise HKJCError("request failed after %d attempts: %s" % (self.retries, last_exc))

        # the endpoint sometimes gzips regardless of Accept-Encoding
        if body[:2] == b"\x1f\x8b":
            body = gzip.decompress(body)
        data = json.loads(body)

        errors = data.get("errors")
        if errors:
            msg = "; ".join(e.get("message", "?") for e in errors)
            if "WHITELIST" in msg.upper():
                raise WhitelistError(
                    msg + " -- HKJC redeployed; run tools/refresh_queries.py"
                )
            raise HKJCError(msg)
        return data.get("data") or {}
