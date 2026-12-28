import ZertifikatBasis

namespace ProjektPruefung03

open ZertifikatBasis

-- Definitionen

#check S_val
#check blockLoZ
#check blockHiZ

-- Summenzerlegung

#check sumLoZ_split
#check sumHiZ_split

-- Akkumulatoridentitäten

#check sumLoZ_acc
#check sumHiZ_acc

-- Blockaddition

#check sumLoZ_step_add
#check sumHiZ_step_add

-- Axiom-Audit

#print axioms sumLoZ_split
#print axioms sumHiZ_split
#print axioms sumLoZ_acc
#print axioms sumHiZ_acc
#print axioms sumLoZ_step_add
#print axioms sumHiZ_step_add

end ProjektPruefung03
