theorem real_pi_in_zertifikat_intervall :

    (meinZertifikat.pi_lower : ℝ) < Real.pi
    ∧
    Real.pi < (meinZertifikat.pi_upper : ℝ) := by

  obtain ⟨h_lo_ex, h_hi_ex⟩ :=
    pi_exact_interval_soundness
      N1_cert N2_cert

  have h_lo_q :
      (meinZertifikat.pi_lower : ℝ) <
        (piLowerMachin N1_cert N2_cert : ℝ) := by

    exact_mod_cast cert_lo_lt_piLowerMachin

  have h_hi_q :
      (piUpperMachin N1_cert N2_cert : ℝ) <
        (meinZertifikat.pi_upper : ℝ) := by

    exact_mod_cast piUpperMachin_lt_cert_hi

  exact
    ⟨lt_trans h_lo_q h_lo_ex,
     lt_trans h_hi_ex h_hi_q⟩

/-!
============================================================
15. DEKLARATIONSPRUEFUNG
============================================================
-/

#check S_val_pos
#check scale_split
#check scaled_cert_div_eq

#check sumLoZ_split
#check sumHiZ_split

#check sumLoZ_eq_multiBlockLoZ
#check sumHiZ_eq_multiBlockHiZ

#check piLowerScaledZ_eq_fast
#check piUpperScaledZ_eq_fast

#check cert_lo_lt_machin_fast
#check machin_fast_lt_cert_hi

#check cert_lo_lt_machin_scaled
#check machin_scaled_lt_cert_hi

#check cert_lo_lt_piLowerMachin
#check piUpperMachin_lt_cert_hi

#check real_pi_in_zertifikat_intervall

/-!
============================================================
16. AXIOM-AUDIT
============================================================
-/

#print axioms cert_lo_lt_machin_fast
#print axioms machin_fast_lt_cert_hi

#print axioms cert_lo_lt_machin_scaled
#print axioms machin_scaled_lt_cert_hi

#print axioms cert_lo_lt_piLowerMachin
#print axioms piUpperMachin_lt_cert_hi

#print axioms real_pi_in_zertifikat_intervall

end ZertifikatVergleich
