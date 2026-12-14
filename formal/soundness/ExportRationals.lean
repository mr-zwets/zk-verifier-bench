import VerifierSoundness

open VerifierSoundness
open VerifierSoundness.WhirM1V2
open VerifierSoundness.WhirM1D13
open VerifierSoundness.FixedProofD28

private def whirRoundName : WhirRound → String
  | .outer_ali_batch     => "outer_ali_batch"
  | .outer_zerocheck_tau => "outer_zerocheck_tau"
  | .outer_zerocheck_sc  => "outer_zerocheck_sc"
  | .outer_shift_beta    => "outer_shift_beta"
  | .outer_shift_sc      => "outer_shift_sc"
  | .outer_eval_batch    => "outer_eval_batch"
  | .outer_eta_batch     => "outer_eta_batch"
  | .r0_fold_pg          => "r0_fold_pg"
  | .r0_sumcheck         => "r0_sumcheck"
  | .r0_ood              => "r0_ood"
  | .r0_query            => "r0_query"
  | .r0_combine          => "r0_combine"
  | .r1_fold_pg          => "r1_fold_pg"
  | .r1_sumcheck         => "r1_sumcheck"
  | .r1_query            => "r1_query"
  | .final_sumcheck      => "final_sumcheck"
  | .digest              => "digest"

private def whir1RoundName : Whir1Round → String
  | .outer_ali_batch     => "outer_ali_batch"
  | .outer_zerocheck_tau => "outer_zerocheck_tau"
  | .outer_zerocheck_sc  => "outer_zerocheck_sc"
  | .outer_shift_beta    => "outer_shift_beta"
  | .outer_shift_sc      => "outer_shift_sc"
  | .outer_eval_batch    => "outer_eval_batch"
  | .outer_eta_batch     => "outer_eta_batch"
  | .r0_fold_pg          => "r0_fold_pg"
  | .r0_sumcheck         => "r0_sumcheck"
  | .r0_query            => "r0_query"
  | .final_sumcheck      => "final_sumcheck"
  | .digest              => "digest"

private def friRoundName : FriRound → String
  | .ali    => "ali"
  | .deep   => "deep"
  | .batch  => "batch"
  | .fold1  => "fold1"
  | .query  => "query"
  | .digest => "digest"

private def ratJson (r : PosRat) : String :=
  s!"[\"{r.num}\", \"{r.den}\"]"

private def whirMapJson (f : WhirRound → PosRat) : String :=
  let entries := allSecurityTerms.map fun r => s!"\"{whirRoundName r}\": {ratJson (f r)}"
  "{" ++ String.intercalate ", " entries ++ "}"

private def whir1MapJson (f : Whir1Round → PosRat) : String :=
  let entries := all1RoundSecurityTerms.map fun r => s!"\"{whir1RoundName r}\": {ratJson (f r)}"
  "{" ++ String.intercalate ", " entries ++ "}"

private def friMapJson (f : FriRound → PosRat) : String :=
  let entries := allFriSecurityTerms.map fun r => s!"\"{friRoundName r}\": {ratJson (f r)}"
  "{" ++ String.intercalate ", " entries ++ "}"

def main : IO Unit := do
  let out :=
    "{\n" ++
    s!"  \"whir_v2_std\": {whirMapJson v2StdErr},\n" ++
    s!"  \"whir_v2_cons\": {whirMapJson v2ConsErr},\n" ++
    s!"  \"whir_v2_std_union16\": {ratJson v2StdUnion16},\n" ++
    s!"  \"whir_v2_std_union_all_steps\": {ratJson v2StdUnionAllSteps},\n" ++
    s!"  \"whir_v2_cons_union16\": {ratJson v2ConsUnion16},\n" ++
    s!"  \"whir_v3a_union16\": {ratJson v3aStdUnion16},\n" ++
    s!"  \"whir_v3b_std_union_all_steps\": {ratJson v3bStdUnionAllSteps},\n" ++
    s!"  \"whir_v3b_cons_union16\": {ratJson v3bConsUnion16},\n" ++
    s!"  \"d13_fast_q18_std\": {whir1MapJson fastQ18StdErr},\n" ++
    s!"  \"d13_fast_q18_cons\": {whir1MapJson fastQ18ConsErr},\n" ++
    s!"  \"d13_fast_q18_std_union11\": {ratJson fastQ18StdUnion11},\n" ++
    s!"  \"d13_fast_q18_std_union_all_steps\": {ratJson fastQ18StdUnionAllSteps},\n" ++
    s!"  \"d13_fast_q18_cons_union11\": {ratJson fastQ18ConsUnion11},\n" ++
    s!"  \"d13_fast_q18_cons_union_all_steps\": {ratJson fastQ18ConsUnionAllSteps},\n" ++
    s!"  \"d13_prod_q17_std\": {whir1MapJson prodQ17StdErr},\n" ++
    s!"  \"d13_prod_q17_std_uopt\": {whir1MapJson prodQ17StdUnionOptErr},\n" ++
    s!"  \"d13_prod_q17_cons\": {whir1MapJson prodQ17ConsErr},\n" ++
    s!"  \"d13_prod_q17_std_union11\": {ratJson prodQ17StdUnion11},\n" ++
    s!"  \"d13_prod_q17_std_uopt_union11\": {ratJson prodQ17StdUnionOpt11},\n" ++
    s!"  \"d13_prod_q17_std_uopt_all_steps\": {ratJson prodQ17StdUnionOptAllSteps},\n" ++
    s!"  \"d13_prod_q17_cons_union11\": {ratJson prodQ17ConsUnion11},\n" ++
    s!"  \"d28_p2\": {friMapJson d28Err},\n" ++
    s!"  \"d28_p2_union5\": {ratJson d28Union5}\n" ++
    "}"
  IO.println out

#eval main
