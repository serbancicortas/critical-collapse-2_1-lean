module

public import CriticalCollapse.Proofs.Remainder.ExteriorScalar
public import CriticalCollapse.Proofs.Remainder.ExteriorScalarTransport
public import CriticalCollapse.Proofs.Remainder.BootOutgoingFactor
public import CriticalCollapse.Proofs.Calc.Schwarz
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXT-BOOT, EXTE-CLOSE §3.4, b1/b2: both actual scalar
transports on the closed common rectangle. The equations, derivative
commutation and square-root factors are proved internally. This
analytic helper uses explicit source bounds, to be supplied by the
normalized radius estimates, rather than a named graph predecessor. -/
theorem exterior_boot_scalar_transports {a b W q α η ε S E B CD C1 C2 Λ : ℝ}
    (hab : a < b) (hb : b < 0) (hW : 0 < W)
    (hq : 0 ≤ q+1/2-η) (hε : 0 ≤ ε) (hS : 0 < S)
    (hE : 0 ≤ E) (hB : 0 ≤ B) (hC1 : 0 ≤ C1)
    {Ω r φ ΩE rE φE : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 2 Λ (Icc a b ×ˢ Icc 0 W) Ω r φ)
    (he : IsDoubleNullSolution 2 Λ (Icc a b ×ˢ Icc 0 W) ΩE rE φE)
    (hsmall : |b|^η ≤ E*ε) :
    let Q := Icc a b ×ˢ Icc 0 W
    let fV := fun p => partialV Q φE p-(1-ε)*partialV Q φ p
    let fU := fun p => partialU Q φE p-(1-ε)*partialU Q φ p
    let F := fun p => -(1-ε)*((partialU Q rE p/rE p-partialU Q r p/r p)*partialV Q φ p+
      (partialV Q rE p/rE p-partialV Q r p/r p)*partialU Q φ p)
    (∀ p ∈ Q, |p.1|/S ≤ r p ∧ |p.1|/S ≤ rE p ∧ rE p ≤ S*|p.1| ∧ 0 ≤ partialV Q rE p) →
    (∀ p ∈ Q,
      |F p-(partialV Q rE p/rE p)*fU p| ≤ C1*ε*|p.1|^(q-η) ∧
      |F p-(partialU Q rE p/rE p)*fV p| ≤ C2*ε*|p.1|^(q-η)) →
    (∀ V ∈ Icc 0 W, |fV (b,V)| ≤ B*|b|^(q+1)) →
    (∀ u ∈ Icc a b, |fU (u,0)| ≤ CD*ε*|u|^(1-α-η)) →
    ∀ p ∈ Q,
      |fV p| ≤ S*(B*E+C1/2)*ε*|p.1|^(q+1-η) ∧
      |fU p| ≤ CD*ε*|p.1|^(1-α-η)+C2*ε*|p.1|^(q-η)*p.2/2 := by
  intro Q fV fU F hsize hsource hedge hzero p hp
  have hcl : Q ⊆ closure (interior Q) := by
    rw [interior_prod_eq,closure_prod_eq,closure_interior_Icc hab.ne,
      closure_interior_Icc hW.ne]
  have hφ : ContDiffOn ℝ 2 φ Q := h.2.2.2.2.1
  have hφE : ContDiffOn ℝ 2 φE Q := he.2.2.2.2.1
  have hφV := Calc.contDiffOn_partialV h.2.1 hφ
  have hφVE := Calc.contDiffOn_partialV he.2.1 hφE
  have hφU := Calc.contDiffOn_partialU h.2.1 hφ
  have hφUE := Calc.contDiffOn_partialU he.2.1 hφE
  have hpos {z : ℝ × ℝ} (hz : z ∈ Q) : 0 < r z ∧ 0 < rE z := by
    have hxp := div_pos (abs_pos.mpr (hz.1.2.trans_lt hb).ne) hS
    exact ⟨hxp.trans_le (hsize z hz).1,hxp.trans_le (hsize z hz).2.1⟩
  have hWave {z : ℝ × ℝ} (hz : z ∈ Q) :
      2*(partialU Q (partialV Q φE) z-(1-ε)*partialU Q (partialV Q φ) z)+
        (partialU Q rE z/rE z)*fV z+(partialV Q rE z/rE z)*fU z = F z :=
    exterior_scalar_difference h he hz hz (hpos hz).1.ne' (hpos hz).2.ne'
  have hRin : ∀ u ∈ Icc a b, HasDerivWithinAt (fun u => rE (u,p.2))
      (partialU Q rE (u,p.2)) (Icc a b) u := by
    intro u hu
    exact Calc.hasDerivWithinAt_slice_partialU (p := (u,p.2)) hp.2
      (he.2.2.2.1.differentiableOn (by norm_num) (u,p.2) ⟨hu,hp.2⟩)
  have hVin : ∀ u ∈ Icc a b, HasDerivWithinAt (fun u => fV (u,p.2))
      (partialU Q (partialV Q φE) (u,p.2)-(1-ε)*partialU Q (partialV Q φ) (u,p.2)) (Icc a b) u := by
    intro u hu
    exact (Calc.hasDerivWithinAt_slice_partialU (p := (u,p.2)) hp.2
      (hφVE.differentiableOn one_ne_zero (u,p.2) ⟨hu,hp.2⟩)).sub
      ((Calc.hasDerivWithinAt_slice_partialU (p := (u,p.2)) hp.2
        (hφV.differentiableOn one_ne_zero (u,p.2) ⟨hu,hp.2⟩)).const_mul (1-ε))
  have HV := exterior_scalar_jet_transport
    (G := fun u => F (u,p.2)-(partialV Q rE (u,p.2)/rE (u,p.2))*fU (u,p.2)) hab hb
    (by linarith only [hq] : 0 ≤ (q+1)-1/2-η) hε hE hB hC1 hS hRin hVin
    (fun u hu => ⟨(hsize (u,p.2) ⟨hu,hp.2⟩).2.1,(hsize (u,p.2) ⟨hu,hp.2⟩).2.2.1⟩)
    (fun u hu => by linarith only [hWave (z := (u,p.2)) ⟨hu,hp.2⟩])
    (fun u hu => by simpa only [add_sub_cancel_right] using (hsource (u,p.2) ⟨hu,hp.2⟩).1)
    hsmall (hedge p.2 hp.2) p.1 hp.1
  have hRout : ∀ v ∈ Icc 0 W, HasDerivWithinAt (fun v => rE (p.1,v))
      (partialV Q rE (p.1,v)) (Icc 0 W) v := by
    intro v hv
    exact Calc.hasDerivWithinAt_slice_partialV (p := (p.1,v)) hp.1
      (he.2.2.2.1.differentiableOn (by norm_num) (p.1,v) ⟨hp.1,hv⟩)
  have hUout : ∀ v ∈ Icc 0 W, HasDerivWithinAt (fun v => fU (p.1,v))
      (partialU Q (partialV Q φE) (p.1,v)-(1-ε)*partialU Q (partialV Q φ) (p.1,v)) (Icc 0 W) v := by
    intro v hv
    have H := (Calc.hasDerivWithinAt_slice_partialV (p := (p.1,v)) hp.1
      (hφUE.differentiableOn one_ne_zero (p.1,v) ⟨hp.1,hv⟩)).sub
      ((Calc.hasDerivWithinAt_slice_partialV (p := (p.1,v)) hp.1
        (hφU.differentiableOn one_ne_zero (p.1,v) ⟨hp.1,hv⟩)).const_mul (1-ε))
    rwa [← DoubleNull.partialU_partialV_comm (p := (p.1,v)) hφE he.2.1 ⟨hp.1,hv⟩ (hcl ⟨hp.1,hv⟩),
      ← DoubleNull.partialU_partialV_comm (p := (p.1,v)) hφ h.2.1 ⟨hp.1,hv⟩ (hcl ⟨hp.1,hv⟩)] at H
  have HU := exterior_boot_outgoing_factor
    (G := fun v => F (p.1,v)-(partialU Q rE (p.1,v)/rE (p.1,v))*fV (p.1,v))
    (B := CD*ε*|p.1|^(1-α-η)) (C := C2*ε*|p.1|^(q-η)) hW hRout hUout
    (fun v hv => (hpos (z := (p.1,v)) ⟨hp.1,hv⟩).2)
    (fun v hv => (hsize (p.1,v) ⟨hp.1,hv⟩).2.2.2)
    (fun v hv => by linarith only [hWave (z := (p.1,v)) ⟨hp.1,hv⟩])
    (fun v hv => (hsource (p.1,v) ⟨hp.1,hv⟩).2) (hzero p.1 hp.1) p.2 hp.2
  exact ⟨HV,HU⟩

end CriticalCollapse.Remainder
