"""Names in a DNS answer are compared whole. A CNAME leads to a name with a zero byte in a
label; the address of another name, equal up to that byte, must not be taken for its."""
import os
import socket
import struct
import subprocess
import sys

TARGET = b"\x03a\0b\x04test\0"
OTHER = b"\x03a\0c\x04test\0"


def answer(q, owner):
    head = q[:2] + b"\x81\x80\0\1\0\2" + q[8:]
    cname = struct.pack("!HHHIH", 0xC00C, 5, 1, 60, len(TARGET)) + TARGET
    return head + cname + owner + struct.pack("!HHIH4s", 1, 1, 60, 4, bytes((127, 0, 0, 1)))


for owner, want in ((TARGET, (0, b"connected\n")), (OTHER, (1, b""))):
    with socket.socket() as tcp, socket.socket(type=socket.SOCK_DGRAM) as udp:
        tcp.bind(("127.0.0.1", 0))
        tcp.listen()
        udp.bind(tcp.getsockname())
        udp.settimeout(0.2)
        port = str(tcp.getsockname()[1])
        env = dict(os.environ, CLEVER_DNS="127.0.0.1", CLEVER_DNS_PORT=port)
        with subprocess.Popen([*sys.argv[1:], port], env=env, stdout=subprocess.PIPE) as client:
            try:
                while client.poll() is None:
                    try:
                        q, addr = udp.recvfrom(512)
                    except socket.timeout:
                        continue
                    if q[-4:] == struct.pack("!HH", 1, 1):
                        udp.sendto(answer(q, owner), addr)
                    else:
                        udp.sendto(q[:2] + b"\x81\x80" + q[4:], addr)
                got = (client.returncode, client.stdout.read())
                assert got == want, (owner, got, want)
            finally:
                if client.poll() is None:
                    client.kill()
print("dns_names ok")
