"""Canonical content digest and seal for evidence packets."""
from copy import deepcopy
import hashlib
import json


def digest(value):
    return hashlib.sha256(json.dumps(value,sort_keys=True,separators=(',',':'),allow_nan=False).encode()).hexdigest()


def seal(packet):
    result=deepcopy(packet)
    result.pop('content_sha256',None)
    result['content_sha256']=digest(result)
    return result
