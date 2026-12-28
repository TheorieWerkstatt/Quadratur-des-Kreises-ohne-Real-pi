import Zertifikat

-- Dieses Modul benoetigt das ORIGINAL vom Generator erzeugte Zertifikat.
-- Fehlt `meinZertifikat`, scheitert die Pruefung bewusst.
#check ZertifikatDaten.meinZertifikat
#print axioms ZertifikatDaten.meinZertifikat
#check ZertifikatDaten.meinZertifikat.cert_pi_lo_pos
#check ZertifikatDaten.meinZertifikat.cert_scale_eq
#check ZertifikatDaten.meinZertifikat.cert_761_unten
#check ZertifikatDaten.meinZertifikat.cert_761_oben
#check ZertifikatDaten.meinZertifikat.cert_10k_unten
#check ZertifikatDaten.meinZertifikat.cert_10k_oben
