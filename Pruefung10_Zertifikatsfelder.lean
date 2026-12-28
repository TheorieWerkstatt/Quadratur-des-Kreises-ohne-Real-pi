import Zertifikat
import QuadraturOhnePi

-- Alle sechs Felder des konkret generierten Zertifikats muessen existieren.
#check ZertifikatDaten.meinZertifikat
#check ZertifikatDaten.meinZertifikat.cert_pi_lo_pos
#check ZertifikatDaten.meinZertifikat.cert_scale_eq
#check ZertifikatDaten.meinZertifikat.cert_761_unten
#check ZertifikatDaten.meinZertifikat.cert_761_oben
#check ZertifikatDaten.meinZertifikat.cert_10k_unten
#check ZertifikatDaten.meinZertifikat.cert_10k_oben
#print axioms ZertifikatDaten.meinZertifikat
