module

public import CriticalCollapse.Proofs.B0ChainA.TraceLimits
public import CriticalCollapse.Proofs.Hyp51.Order45

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set Filter Topology B0 Elem

/-- Graph node B0-HYP51: every finite
coordinate word of a REG41 extension agrees with the original word on Region II.
Both derivative domains remain the frozen within-domain domains. -/
theorem hyp51_word_restrict {R S : Set (ℝ × ℝ)} (hR : UniqueDiffOn ℝ R)
    (hS : UniqueDiffOn ℝ S) (hRS : R ⊆ S) {N j : ℕ} {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ N f R) (hg : ContDiffOn ℝ N g S)
    (he : EqOn f g R) (hj : j ≤ N) (w : Fin j → Bool) :
    EqOn (reg41Word R j w f) (reg41Word S j w g) R :=
  B0.Hyp51.word_eq_common hR hS hR Subset.rfl hRS hf hg he j hj w

/-- Graph node B0-HYP51:
ALL V-dependent terms in the displayed Section 4.3.3 rows disappear in the
one-sided cone limit. This is a quantitative trace-table helper on selected
REG41 fields; the displayed interior bounds are explicit source data, not a
named fragment of IN41. The same coefficient C works for every u_in. -/
theorem hyp51_trace_rows {n : ℕ} (hn : 4 ≤ n) {Λ uIn C : ℝ} (hΛ : Λ < 0)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ
      (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) Ω r φ)
    (hbounds :
      let D := toUV n '' regionII n Λ uIn ∪ coneC0minus uIn
      let q := b0c n ^ 2
      let N : ℝ := n
      let l : ℝ × ℝ → ℝ := fun p => Real.log (Ω p)
      let dU := partialU D
      let dV := partialV D
      let uC : ℝ → ℝ := fun V => uCurve (b0c n) Λ (-|V| ^ (2 * n))
      ∀ p ∈ toUV n '' regionII n Λ uIn,
        |dV φ p| ≤ C * (|p.2| ^ (N-1) * |p.1| ^ (-(1/2) : ℝ) + |p.1| ^ (q+1)) ∧
        |dU (dV φ) p| ≤ C * (|p.2| ^ (N-1) * |p.1| ^ (-(3/2) : ℝ) + |p.1| ^ q) ∧
        |dV l p| ≤ C * (|p.1| ^ (q+1) + |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ)) ∧
        |dV (dV r) p| ≤ C * (|p.1| ^ (2*q+3) +
          |p.1| ^ (q+2) * |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (2*N-2)) ∧
        |Real.sqrt (r p) * dV (dV φ) p| ≤ C * (|p.2| ^ (N-2) + |p.1| ^ (2*q+5/2)) ∧
        |dU (dV (dV φ)) p| ≤ C * (|p.1| ^ (-(3/2) : ℝ) * |p.2| ^ (N-2) + |p.1| ^ (2*q+1)) ∧
        |dU (dV l) p| ≤ C * (|p.1| ^ q + |p.2| ^ (N-1) * |p.1| ^ (-(3/2) : ℝ)) ∧
        |dV (dV l) p| ≤ C * (|p.1| ^ (2*q+2) + |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ)) ∧
        |dU (dV (dV r)) p| ≤ C * (|p.1| ^ (2*q+2) +
          |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ) * |p.1| ^ (q+1)) ∧
        |dV (dV (dV r)) p| ≤ C * (|p.1| ^ (3*q+4) +
          |p.1| ^ (q+2) * |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (2*N-3)) ∧
        |Real.sqrt (r p) * dV (dV (dV φ)) p| ≤ C * (|p.1| ^ (3*q+7/2) + |p.2| ^ (N-3) +
          |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) * |p.1| ^ (q+3/2)) ∧
        |dV (dV (dV l)) p| ≤ C * (|p.1| ^ (3*q+3) +
          |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (N-3) * |p.1| ^ (-(1/2) : ℝ)) ∧
        |dV (dV (dV (dV r))) p| ≤ C * (|p.1| ^ (4*q+5) +
          |p.1| ^ (q+2) * |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (N-3))) :
    let D := toUV n '' regionII n Λ uIn ∪ coneC0minus uIn
    let q := b0c n ^ 2
    let l : ℝ × ℝ → ℝ := fun p => Real.log (Ω p)
    let dU := partialU D
    let dV := partialV D
    ∀ u ∈ Ico uIn 0,
      |dV φ (u,0)| ≤ C * |u| ^ (q+1) ∧
      |dU (dV φ) (u,0)| ≤ C * |u| ^ q ∧
      |dV l (u,0)| ≤ C * |u| ^ (q+1) ∧
      |dV (dV r) (u,0)| ≤ C * |u| ^ (2*q+3) ∧
      |Real.sqrt (r (u,0)) * dV (dV φ) (u,0)| ≤ C * |u| ^ (2*q+5/2) ∧
      |dU (dV (dV φ)) (u,0)| ≤ C * |u| ^ (2*q+1) ∧
      |dU (dV l) (u,0)| ≤ C * |u| ^ q ∧
      |dV (dV l) (u,0)| ≤ C * |u| ^ (2*q+2) ∧
      |dU (dV (dV r)) (u,0)| ≤ C * |u| ^ (2*q+2) ∧
      |dV (dV (dV r)) (u,0)| ≤ C * |u| ^ (3*q+4) ∧
      |Real.sqrt (r (u,0)) * dV (dV (dV φ)) (u,0)| ≤ C * |u| ^ (3*q+7/2) ∧
      |dV (dV (dV l)) (u,0)| ≤ C * |u| ^ (3*q+3) ∧
      |dV (dV (dV (dV r))) (u,0)| ≤ C * |u| ^ (4*q+5) := by
  dsimp only at hbounds ⊢
  let D := toUV n '' regionII n Λ uIn ∪ coneC0minus uIn
  let q := b0c n ^ 2
  let l : ℝ × ℝ → ℝ := fun p => Real.log (Ω p)
  have hD := hsol.2.1
  have hφ := hsol.2.2.2.2.1
  have hr := hsol.2.2.2.1
  have hl : ContDiffOn ℝ 3 l D := hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have p1 : ContDiffOn ℝ 2 (partialV D φ) D := Calc.contDiffOn_partialV hD hφ
  have p2 : ContDiffOn ℝ 1 (partialV D (partialV D φ)) D := Calc.contDiffOn_partialV hD p1
  have p3 := (Calc.contDiffOn_partialV hD p2).continuousOn
  have pu1 := (Calc.contDiffOn_partialU hD p1).continuousOn
  have pu2 := (Calc.contDiffOn_partialU hD p2).continuousOn
  have l1 : ContDiffOn ℝ 2 (partialV D l) D := Calc.contDiffOn_partialV hD hl
  have l2 : ContDiffOn ℝ 1 (partialV D (partialV D l)) D := Calc.contDiffOn_partialV hD l1
  have l3 := (Calc.contDiffOn_partialV hD l2).continuousOn
  have lu1 := (Calc.contDiffOn_partialU hD l1).continuousOn
  have r1 : ContDiffOn ℝ 3 (partialV D r) D := Calc.contDiffOn_partialV hD hr
  have r2 : ContDiffOn ℝ 2 (partialV D (partialV D r)) D := Calc.contDiffOn_partialV hD r1
  have r3 : ContDiffOn ℝ 1 (partialV D (partialV D (partialV D r))) D := Calc.contDiffOn_partialV hD r2
  have r4 := (Calc.contDiffOn_partialV hD r3).continuousOn
  have ru2 := (Calc.contDiffOn_partialU hD r2).continuousOn
  intro u hu
  have hAbs : Tendsto (fun V : ℝ => |V|) (𝓝[<] 0) (𝓝 0) := by
    simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hp (s : ℝ) (hs : 0 < s) : Tendsto (fun V : ℝ => |V| ^ s) (𝓝[<] 0) (𝓝 0) :=
    hAbs.rpow_const_nhds_zero hs
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hP1 := hp ((n : ℝ)-1) (by linarith)
  have hP2 := hp ((n : ℝ)-2) (by linarith)
  have hP3 := hp ((n : ℝ)-3) (by linarith)
  have hP4 := hp (2*(n : ℝ)-2) (by linarith)
  have hP5 := hp (2*(n : ℝ)-3) (by linarith)
  have hE1 := hyp51_curve_errors_vanish hn hΛ 1 (by omega)
  have hE2 := hyp51_curve_errors_vanish hn hΛ 2 (by omega)
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at hE1 hE2
  have bd {f : ℝ × ℝ → ℝ} {B : ℝ} {e : ℝ → ℝ}
      (hf : ContinuousOn f D) (he : Tendsto e (𝓝[<] 0) (𝓝 0))
      (hb : ∀ V ∈ Ioo (b0VC n Λ u) 0, |f (u,V)| ≤ C * (B+e V)) : |f (u,0)| ≤ C*B :=
    hyp51_bound_at_cone (by omega) hΛ hu hf he hb
  have raw (V : ℝ) (hV : V ∈ Ioo (b0VC n Λ u) 0) :=
    hbounds (u,V) ((reg41_region_iff (by omega) hΛ).2 ⟨hu.1,hu.2,hV.1.le,hV.2⟩)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply bd p1.continuousOn (by simpa using hP1.mul_const (|u| ^ (-(1/2) : ℝ)))
    intro V hV
    simpa [D,q,l,add_comm] using (raw V hV).1
  · apply bd pu1 (by simpa using hP1.mul_const (|u| ^ (-(3/2) : ℝ)))
    intro V hV
    simpa [D,q,l,add_comm] using (raw V hV).2.1
  · exact bd l1.continuousOn hE1 (fun V hV => by simpa [D,q,l] using (raw V hV).2.2.1)
  · apply bd r2.continuousOn
      (by simpa only [mul_zero,zero_add] using (hE1.const_mul (|u| ^ (q+2))).add hP4)
    intro V hV
    simpa [D,q,l,mul_assoc,add_assoc] using (raw V hV).2.2.2.1
  · apply bd (hr.continuousOn.sqrt.mul p2.continuousOn) hP2
    intro V hV
    simpa [D,q,l,add_comm] using (raw V hV).2.2.2.2.1
  · apply bd pu2 (by simpa using hP2.const_mul (|u| ^ (-(3/2) : ℝ)))
    intro V hV
    simpa [D,q,l,add_comm] using (raw V hV).2.2.2.2.2.1
  · exact bd lu1 (by simpa using hP1.mul_const (|u| ^ (-(3/2) : ℝ)))
      (fun V hV => by simpa [D,q,l] using (raw V hV).2.2.2.2.2.2.1)
  · exact bd l2.continuousOn hE2 (fun V hV => by simpa [D,q,l] using (raw V hV).2.2.2.2.2.2.2.1)
  · exact bd ru2 (by simpa using hE1.mul_const (|u| ^ (q+1)))
      (fun V hV => by simpa [D,q,l] using (raw V hV).2.2.2.2.2.2.2.2.1)
  · apply bd r3.continuousOn
      (by simpa only [mul_zero,zero_add] using (hE2.const_mul (|u| ^ (q+2))).add hP5)
    intro V hV
    simpa [D,q,l,mul_assoc,add_assoc] using (raw V hV).2.2.2.2.2.2.2.2.2.1
  · apply bd (hr.continuousOn.sqrt.mul p3)
      (by simpa using hP3.add (hE2.mul_const (|u| ^ (q+3/2))))
    intro V hV
    simpa [D,q,l,add_assoc] using (raw V hV).2.2.2.2.2.2.2.2.2.2.1
  · apply bd l3
      (by simpa using hE2.add (hP3.mul_const (|u| ^ (-(1/2) : ℝ))))
    intro V hV
    simpa [D,q,l,add_assoc] using (raw V hV).2.2.2.2.2.2.2.2.2.2.2.1
  · apply bd r4
      (by simpa only [mul_zero,zero_add] using (hE2.const_mul (|u| ^ (q+2))).add hP3)
    intro V hV
    simpa [D,q,l,mul_assoc,add_assoc] using (raw V hV).2.2.2.2.2.2.2.2.2.2.2.2

end CriticalCollapse.B0ChainA
