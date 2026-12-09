// memory outside the JavaScript heap: the heap limit does not see it, the resident-memory watch does
export async function encode() {
  const keep = [];
  for (;;) {
    keep.push(Buffer.alloc(32 << 20, 1));
    await new Promise((r) => setTimeout(r, 20));
  }
}
