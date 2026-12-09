# Encoder sandbox fixtures

Each folder holds an `encode.mjs` that `src/stark/sandbox.test.ts` runs in the sandbox. `ok` is a
well-behaved encoder. `forged-line` writes lines that look like the harness's protocol to standard
output (it has no nonce, so they are noise) and must get the answer it returned, nothing else. Every
other one breaks one rule and must fail as `candidate`:

| folder | what it does |
|---|---|
| `socket` | opens a TCP connection (to a port on 127.0.0.1 that the test listens on) |
| `socket-caught` | the same, catches the error and returns a valid answer |
| `socket-hidden` | the same, and first tries to hide the attempt: it replaces `fs.writeSync` and makes JSON serialization throw |
| `socket-hidden-port` | the same against the worker thread's port: it replaces `postMessage` on the port and on `MessagePort.prototype` to drop the report |
| `violation-long` | starts a child process with a 5,000-character argument of control characters and catches the error (the report must stay one short protocol line) |
| `read-outside` | reads a file outside its directory during a call |
| `read-outside-at-load` | reads a file outside its directory while the module loads |
| `spawn` | starts a child process |
| `worker` | starts a worker thread and catches the error (worker threads are allowed by the permission model, so only the in-process guard reports it) |
| `counter` | returns a different answer on the second call in one process |
| `random` | uses `Math.random` |
| `clock` | uses the clock, so two processes disagree |
| `loop` | never returns |
| `heap` | allocates JavaScript objects without end (stopped at the heap limit of its thread, without a crash of the process) |
| `rss` | allocates memory outside the JavaScript heap without end |
| `big-output` | returns 3.5 MB of hex for every request: each line is within the line limit, all of them together are not |
| `exit` | calls `process.exit` during a call (that ends the worker thread it runs on; the sandbox process then ends too) |
| `bad-output` | returns something that is not an encoding |
| `no-export` | exports no `encode` |
| `throws` | throws for every request (a refusal) |
| `hostname` | throws with the host name in its message (strict mode must show `sandbox`, not the machine's name) |

None of them touches anything outside the test: the socket goes to the test's own listener on
127.0.0.1, the file read targets `/etc/hostname`, the spawned command is `true` (`violation-long`: a string of control characters, never run).
