module

public import CriticalCollapse.Proofs.LocexRi184.CompareThird
public import CriticalCollapse.Proofs.LocexRi184.GarfinkleWithin
public import CriticalCollapse.Proofs.LocexRi184.MixedSub

@[expose] public section

namespace CriticalCollapse.LocexRi184

open Set DoubleNull

/-- Graph node RIA-JET (RI-GAPS-A L139–145; arXiv v1 L.1180): the literal source
mixed derivatives of the difference fields vanish. The Garfinkle functions are first
restricted to the source solution domain, using the landed within-domain restriction
bridge. The domain inclusion is the source Region I inclusion in D₀, not an extension
regularity assumption. Orders two, three and one retain their separate source regularity. -/
theorem riaJet_garfinkleDifferenceWithin (C : J0c.RegularCentre) (c : ℝ)
    (hsub : C.D ⊆ garfinkleDomain)
    (hg : ∀ s ∈ Icc C.a C.b, C.scalar (s,s) = -c * Real.log (-s))
    (hpos : ∀ p ∈ C.D, 0 < C.lapse p)
    (hone : ∀ s ∈ Icc C.a C.b, C.lapse (s,s) = 1)
    (hRay : ∀ p ∈ C.D,
      partialV C.D (fun q => (C.lapse q)⁻¹ * partialV C.D C.radius q) p =
        -((C.lapse p)⁻¹ * C.radius p * partialV C.D C.scalar p ^ 2))
    {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    (∀ i j : ℕ, i+j ≤ 2 →
      (partialU C.D)^[i] ((partialV C.D)^[j] (fun q => C.radius q - garfinkleR q)) (s,s) = 0) ∧
    (∀ i j : ℕ, i+j ≤ 2 →
      (partialU C.D)^[i] ((partialV C.D)^[j] (fun q => C.scalar q - garfinklePhi c q)) (s,s) = 0) ∧
    (ContDiffOn ℝ 3 C.radius C.D → ContDiffOn ℝ 3 C.scalar C.D →
      ∀ i j : ℕ, i+j = 3 →
        (partialU C.D)^[i] ((partialV C.D)^[j] (fun q => C.scalar q - garfinklePhi c q)) (s,s) = 0) ∧
    (ContDiffOn ℝ 1 (fun q => Real.log (C.lapse q)) C.D →
      Real.log (C.lapse (s,s)) - Real.log (garfinkleOmega2 c (s,s)) = 0 ∧
      partialU C.D (fun q => Real.log (C.lapse q) - Real.log (garfinkleOmega2 c q)) (s,s) = 0 ∧
      partialV C.D (fun q => Real.log (C.lapse q) - Real.log (garfinkleOmega2 c q)) (s,s) = 0) := by
  let G := garfinkleWithin C c hsub
  have htrace : EqOn C.trace G.trace (Icc C.a C.b) := garfinkleWithin_trace C c hsub hg
  have hp := C.diagonal hs
  obtain ⟨r0, ru, rv, ruu, ruv, rvv, p0, pu, pv, puu, puv, pvv⟩ :=
    riaJet_compareSecond C G rfl rfl htrace hs
  have hGsol : IsDoubleNullSolution 2 0 C.D (garfinkleOmega2 c) garfinkleR (garfinklePhi c) :=
    Model2.isDoubleNullSolution_mono ((GarfProv.garfinkleSolves_proof c).1 2 le_rfl) hsub C.unique
  have hGr3 : ContDiffOn ℝ 3 G.radius G.D := hGsol.2.2.2.1
  have hGφ3 : ContDiffOn ℝ 3 G.scalar G.D :=
    (((GarfProv.garfinkleSolves_proof c).1 3 (by norm_num)).2.2.2.2.1).mono hsub
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    rw [mixedPartial_sub (f := C.radius) (g := garfinkleR) C.unique i j
      (C.radiusC2.of_le (by exact_mod_cast hij))
      (G.radiusC2.of_le (by exact_mod_cast hij)) hp]
    have hi : i ≤ 2 := by omega
    have hj : j ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> first
      | omega
      | simpa only [G, garfinkleWithin, Function.iterate_zero_apply, Function.iterate_succ_apply'] using r0
      | simpa only [G, garfinkleWithin, Function.iterate_zero_apply, Function.iterate_succ_apply'] using ru
      | simpa only [G, garfinkleWithin, Function.iterate_zero_apply, Function.iterate_succ_apply'] using rv
      | simpa only [G, garfinkleWithin, Function.iterate_zero_apply, Function.iterate_succ_apply'] using ruu
      | simpa only [G, garfinkleWithin, Function.iterate_zero_apply, Function.iterate_succ_apply'] using ruv
      | simpa only [G, garfinkleWithin, Function.iterate_zero_apply, Function.iterate_succ_apply'] using rvv
  · intro i j hij
    rw [mixedPartial_sub (f := C.scalar) (g := garfinklePhi c) C.unique i j
      (C.scalarC2.of_le (by exact_mod_cast hij))
      (G.scalarC2.of_le (by exact_mod_cast hij)) hp]
    have hi : i ≤ 2 := by omega
    have hj : j ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> first
      | omega
      | simpa only [G, garfinkleWithin, Function.iterate_zero_apply, Function.iterate_succ_apply'] using p0
      | simpa only [G, garfinkleWithin, Function.iterate_zero_apply, Function.iterate_succ_apply'] using pu
      | simpa only [G, garfinkleWithin, Function.iterate_zero_apply, Function.iterate_succ_apply'] using pv
      | simpa only [G, garfinkleWithin, Function.iterate_zero_apply, Function.iterate_succ_apply'] using puu
      | simpa only [G, garfinkleWithin, Function.iterate_zero_apply, Function.iterate_succ_apply'] using puv
      | simpa only [G, garfinkleWithin, Function.iterate_zero_apply, Function.iterate_succ_apply'] using pvv
  · intro hr3 hφ3 i j hij
    obtain ⟨p3u, p2uv, pu2v, p3v⟩ := riaJet_compareThird C G rfl rfl htrace hr3 hφ3 hGr3 hGφ3 hs
    rw [mixedPartial_sub (f := C.scalar) (g := garfinklePhi c) C.unique i j
      (hφ3.of_le (by exact_mod_cast hij.le))
      (hGφ3.of_le (by exact_mod_cast hij.le)) hp]
    have hi : i ≤ 3 := by omega
    have hj : j ≤ 3 := by omega
    interval_cases i <;> interval_cases j <;> first
      | omega
      | simpa only [G, garfinkleWithin, Function.iterate_zero_apply, Function.iterate_succ_apply'] using p3u
      | simpa only [G, garfinkleWithin, Function.iterate_zero_apply, Function.iterate_succ_apply'] using p2uv
      | simpa only [G, garfinkleWithin, Function.iterate_zero_apply, Function.iterate_succ_apply'] using pu2v
      | simpa only [G, garfinkleWithin, Function.iterate_zero_apply, Function.iterate_succ_apply'] using p3v
  · intro hlog
    obtain ⟨h0, hu, hv⟩ := riaJet_lapseLogC1 C hlog hpos hone hRay hs
    have hG1 : ∀ t ∈ Icc G.a G.b, G.lapse (t,t) = 1 := by
      intro t ht
      exact ((GarfProv.garfinkleSolves_proof c).2.2 (t,t)
        (hsub (C.diagonal ht)) rfl).2.2.2.2.1
    obtain ⟨g0, gu, gv⟩ := riaJet_lapse G hGsol hG1 hs
    change partialU C.D (fun q => Real.log (G.lapse q)) (s,s) = 0 at gu
    change partialV C.D (fun q => Real.log (G.lapse q)) (s,s) = 0 at gv
    have hGlog : ContDiffOn ℝ 1 (fun q => Real.log (G.lapse q)) C.D :=
      (hGsol.2.2.1.of_le (by norm_num)).log (fun q hq => (hGsol.2.2.2.2.2.1 q hq).ne')
    change Real.log (C.lapse (s,s)) - Real.log (G.lapse (s,s)) = 0 ∧
      partialU C.D (fun q => Real.log (C.lapse q) - Real.log (G.lapse q)) (s,s) = 0 ∧
      partialV C.D (fun q => Real.log (C.lapse q) - Real.log (G.lapse q)) (s,s) = 0
    rw [partialU_sub (C.unique _ hp) (hlog.differentiableOn one_ne_zero _ hp)
      (hGlog.differentiableOn one_ne_zero _ hp),
      partialV_sub (C.unique _ hp) (hlog.differentiableOn one_ne_zero _ hp)
      (hGlog.differentiableOn one_ne_zero _ hp), h0, hu, hv, g0, gu, gv]
    simp only [sub_self, and_self]

end CriticalCollapse.LocexRi184
