import Zertifikat

namespace ProjektPruefung05

open ZertifikatDaten
open QuadraturOhnePi

-- Skalierung

#check scale_pi_val

-- Zertifikatszahlen

#check pi_lo_num_val
#check pi_hi_num_val

-- 761-Stellen-Zertifikat

#check z_761_val

-- 10000-Stellen-Zertifikat

#check z_10k_val

-- Vollständige Zertifikatsstruktur

#check meinZertifikat

-- Prüfung der Zertifikatsfelder

#check meinZertifikat.cert_pi_lo_pos
#check meinZertifikat.cert_scale_eq
#check meinZertifikat.cert_761_unten
#check meinZertifikat.cert_761_oben
#check meinZertifikat.cert_10k_unten
#check meinZertifikat.cert_10k_oben

-- Axiom-Audit

#print axioms meinZertifikat

end ProjektPruefung05
