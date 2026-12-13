module

public import CriticalCollapse.Proofs.H4Glue.Monomial

@[expose] public section
namespace CriticalCollapse.H4Glue

/-- Graph node H4-R4II (H4-CHECK L104–106): comparison of source
monomials using the Region II relations W ≤ U ≤ 1 and V^n ≤ K W.
The latter is the weaker consequence of uC-VC comparability used at
arXiv v1 L.1809,1772. All losses are absorbed into K^4 before the point. -/
theorem h4R4II_monomial_le {U V W K n a b c A B D l t : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W)
    (hl : 0 ≤ l) (ht : 0 ≤ t) (hlt : l+t ≤ 4)
    (ha : A ≤ a+l) (hb : B+n*(l+t) ≤ b) (hc : D ≤ c+t) :
    sourceMonomial U V W (a,b,c) ≤ K^4*sourceMonomial U V W (A,B,D) := by
  have hW1 : W ≤ 1 := hWU.trans hU1
  have hK0 : 0 ≤ K := le_trans (by norm_num) hK
  have hratioU : V^n/U ≤ K := (div_le_iff₀ hU).2
    (hcurve.trans (mul_le_mul_of_nonneg_left hWU hK0))
  have hratioW : V^n/W ≤ K := (div_le_iff₀ hW).2 hcurve
  have h1 := Real.rpow_le_one hU.le hU1 (sub_nonneg.mpr ha)
  have h2 := Real.rpow_le_one hV.le hV1 (sub_nonneg.mpr hb)
  have h3 := Real.rpow_le_one hW.le hW1 (sub_nonneg.mpr hc)
  have h4 := Real.rpow_le_rpow (by positivity : 0 ≤ V^n/U) hratioU hl
  have h5 := Real.rpow_le_rpow (by positivity : 0 ≤ V^n/W) hratioW ht
  have he : sourceMonomial U V W (a,b,c) =
      sourceMonomial U V W (A,B,D)*
        U^(a+l-A)*V^(b-(B+n*(l+t)))*W^(c+t-D)*(V^n/U)^l*(V^n/W)^t := by
    simp only [sourceMonomial,
      Real.div_rpow (Real.rpow_nonneg hV.le n) hU.le,
      Real.div_rpow (Real.rpow_nonneg hV.le n) hW.le,
      Real.rpow_add hU, Real.rpow_add hW,
      Real.rpow_sub hU, Real.rpow_sub hV, Real.rpow_sub hW,
      Real.rpow_add hV, Real.rpow_mul hV.le]
    rw [Real.rpow_add (Real.rpow_pos_of_pos hV n)]
    field_simp
  rw [he]
  calc _ ≤ sourceMonomial U V W (A,B,D)*1*1*1*(K^l)*(K^t) := by
         gcongr <;> (first | assumption | (unfold sourceMonomial; positivity))
       _ = sourceMonomial U V W (A,B,D)*K^(l+t) := by
         rw [Real.rpow_add (lt_of_lt_of_le zero_lt_one hK)]; ring
       _ ≤ sourceMonomial U V W (A,B,D)*K^(4:ℝ) := by
         gcongr <;> (first | assumption | (unfold sourceMonomial; positivity))
       _ = _ := by norm_num [Real.rpow_natCast]; ring

end CriticalCollapse.H4Glue
