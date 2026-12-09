// Worker thread of the tamper pool (tamper.ts `runCases`). It gets the entry, the honest runs and the
// sandbox options once (workerData), then batches of cases. A batch that needs the encoder starts one
// sandbox process. A failure is sent back with its class and ends the pool.
import { parentPort, workerData } from 'node:worker_threads';
import { createProcessor, type ProcessorContext, type TamperCase } from './tamper.js';
import { StarkFailure } from './types.js';

if (!parentPort) throw new Error('tamper-worker.ts is a worker thread');
const port = parentPort;
const fail = (e: unknown) => port.postMessage(e instanceof StarkFailure
  ? { type: 'failure', failClass: e.failClass, gate: e.gate, detail: e.message }
  : { type: 'failure', failClass: null, gate: 'reject', detail: String((e as Error)?.stack ?? e) });

let process: ReturnType<typeof createProcessor> | undefined;
try {
  process = createProcessor(workerData as ProcessorContext);
} catch (e) {
  fail(e);
}
port.on('message', (m: { batch: number; cases: TamperCase[] }) => {
  if (!process) return;
  process(m.cases).then((r) => port.postMessage({ type: 'done', batch: m.batch, ...r }), fail);
});
