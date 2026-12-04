include GoblintCil.Cil
module Errormsg = GoblintCil.Errormsg
module Alpha = GoblintCil.Alpha
module Pretty = GoblintCil.Pretty
module Inthash = GoblintCil.Inthash
module Util = GoblintCil.Util
module Feature = GoblintCil.Feature
module Escape = GoblintCil.Escape
module Cilutil = GoblintCil.Cilutil
module Frontc = GoblintCil.Frontc

module Rmtmps = struct
  let removeUnusedTemps = GoblintCil.RmUnused.removeUnused
end

module Mergecil = GoblintCil.Mergecil
module Stats = GoblintCil.Stats
module Partial = Makecfg.MakeCFG

module Cilint = struct
  include GoblintCil.Cilint

  let to_int = int_of_cilint
  let is_int i = is_int_cilint i
end
