import N15.RankSearch
import N15.RankPatterns

namespace Erdos272.N15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankCatalogue_checked : rankCatalogueCheck rankCatalogue = true := by
  native_decide

end Erdos272.N15

#print axioms Erdos272.N15.rankCatalogue_checked
