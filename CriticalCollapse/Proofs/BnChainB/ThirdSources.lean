module

public import CriticalCollapse.Proofs.BnChainB.SourceDifferentiation

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set

/-- Graph node BNCD-TU, simplified first scalar-source derivative
(BNCD-CLOSE §3.6). Substituting the undivided scalar equation removes
the apparent quadratic-radius denominator before the next derivative. -/
theorem bncdTU_scalar_source_first {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hcl : D ⊆ closure (interior D)) (hr : ∀ p ∈ D, r p ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (scalarWaveSource D r φ) p =
      -((Λ/2)*Ω p*r p*partialV D φ p+
        partialU D r p*partialV D (partialV D φ) p+
        partialV D (partialV D r) p*partialU D φ p+
        3*partialV D r p*scalarWaveSource D r φ p)/(2*r p) := by
  rw [(bncdTU_first_source_identities hs hcl hr hp).2.1]
  unfold scalarWaveSource
  field_simp [hr p hp]
  ring

/-- Graph node BNCD-TU, affine bound for the third-jet sources
(BNCD-CLOSE §3.6). Entries 0-9 are known zeroth, first and second
jets; entries 10-11 are the unknown third radius/scalar jets. Uniform
coefficient bounds come from their exact rational formulas on a
compact box with positive radius, not from an assumed third-jet bound. -/
theorem bncdTU_third_source_polynomials (Λ m M : ℝ) (hm : 0 < m) (hM : 1 ≤ M) :
    ∃ A > 0, ∃ B > 0, ∀ x : Fin 12 → ℝ,
      (∀ i : Fin 12, i.val < 10 → |x i| ≤ M) → m ≤ x 0 →
      let G := -(x 2*x 5+x 4*x 3)/(2*x 0)
      let R := (Λ/2)*x 1*x 0
      let R₁ := (Λ/2)*x 1*(x 0*x 6+x 4)
      let G₁ := -(R*x 5+x 2*x 8+x 7*x 3+3*x 4*G)/(2*x 0)
      |(Λ/2)*x 1*(x 0*((x 6)^2+x 9)+2*x 4*x 6+x 7)|+
      |-(R₁*x 5+2*R*x 8+x 2*x 11+x 10*x 3+4*x 7*G+5*x 4*G₁)/(2*x 0)|+
      |-G₁*x 5-2*G*x 8-x 3*x 11+(Λ/2)*x 1*((x 6)^2+x 9)| ≤
        A*(|x 10|+|x 11|)+B := by
  let G (x : Fin 12 → ℝ) := -(x 2*x 5+x 4*x 3)/(2*x 0)
  let R (x : Fin 12 → ℝ) := (Λ/2)*x 1*x 0
  let R₁ (x : Fin 12 → ℝ) := (Λ/2)*x 1*(x 0*x 6+x 4)
  let G₁ (x : Fin 12 → ℝ) := -(R x*x 5+x 2*x 8+x 7*x 3+3*x 4*G x)/(2*x 0)
  let F : (Fin 12 → ℝ) → Fin 3 → ℝ := fun x =>
    ![(Λ/2)*x 1*(x 0*((x 6)^2+x 9)+2*x 4*x 6+x 7),
      -(R₁ x*x 5+2*R x*x 8+x 2*x 11+x 10*x 3+4*x 7*G x+5*x 4*G₁ x)/(2*x 0),
      -G₁ x*x 5-2*G x*x 8-x 3*x 11+(Λ/2)*x 1*((x 6)^2+x 9)]
  let K : Set (Fin 12 → ℝ) := Metric.closedBall 0 M ∩ {x | m ≤ x 0}
  have hK : IsCompact K := (isCompact_closedBall (0 : Fin 12 → ℝ) M).inter_right
    (isClosed_le continuous_const (continuous_apply 0))
  have hc : ContinuousOn F K := by
    intro x hx
    have hx0 : 0 < x 0 := hm.trans_le hx.2
    have hi (i : Fin 12) : ContinuousAt (fun y : Fin 12 → ℝ => y i) x :=
      (continuous_apply i).continuousAt
    have hG : ContinuousAt G x :=
      (((hi 2).mul (hi 5)).add ((hi 4).mul (hi 3))).neg.div
        ((hi 0).const_mul 2) (by positivity)
    have hR : ContinuousAt R x := by dsimp [R]; fun_prop
    have hR₁ : ContinuousAt R₁ x := by dsimp [R₁]; fun_prop
    have hG₁ : ContinuousAt G₁ x :=
      ((((hR.mul (hi 5)).add ((hi 2).mul (hi 8))).add ((hi 7).mul (hi 3))).add
        (((hi 4).const_mul 3).mul hG)).neg.div ((hi 0).const_mul 2) (by positivity)
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp only [F,Matrix.cons_val_zero',Matrix.cons_val_succ']
    · fun_prop
    · exact ((((((hR₁.mul (hi 5)).add ((hR.const_mul 2).mul (hi 8))).add
        ((hi 2).mul (hi 11))).add ((hi 10).mul (hi 3))).add
        (((hi 7).const_mul 4).mul hG)).add (((hi 4).const_mul 5).mul hG₁)).neg.div
        ((hi 0).const_mul 2) (by positivity)
    · exact (((hG₁.neg.mul (hi 5)).sub ((hG.const_mul 2).mul (hi 8))).sub
        ((hi 3).mul (hi 11))).add
        (((hi 1).const_mul (Λ/2)).mul (((hi 6).pow 2).add (hi 9)))
  obtain ⟨N₀,hN₀⟩ := hK.bddAbove_image hc.norm
  let N := max 1 N₀
  have hN : 0 < N := zero_lt_one.trans_le (le_max_left _ _)
  have hbox (x : Fin 12 → ℝ) (hx : ∀ i, |x i| ≤ M) (hr : m ≤ x 0) :
      ∀ i, |F x i| ≤ N := by
    have hxK : x ∈ K := by
      refine ⟨?_,hr⟩
      rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ M)]
      intro i
      simpa only [Real.norm_eq_abs] using hx i
    have hb : ‖F x‖ ≤ N := (hN₀ (mem_image_of_mem _ hxK)).trans (le_max_right _ _)
    intro i
    exact (show |F x i| ≤ ‖F x‖ by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (F x) i).trans hb
  refine ⟨4*N,by positivity,3*N,by positivity,?_⟩
  intro x hx hr
  let base (a b : ℝ) : Fin 12 → ℝ := fun i =>
    if i.val = 10 then a else if i.val = 11 then b else x i
  have hunit (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
      ∀ i, |F (base a b) i| ≤ N := by
    apply hbox _ _ (by simpa [base] using hr)
    intro i
    dsimp [base]
    split_ifs with h10 h11
    · exact ha.trans hM
    · exact hb.trans hM
    · exact hx i (by omega)
  have hzero := hunit 0 0 (by norm_num) (by norm_num)
  have hten := hunit 1 0 (by norm_num) (by norm_num)
  have heleven := hunit 0 1 (by norm_num) (by norm_num)
  have hid (i : Fin 3) : F x i = F (base 0 0) i+
      x 10*(F (base 1 0) i-F (base 0 0) i)+x 11*(F (base 0 1) i-F (base 0 0) i) := by
    fin_cases i <;> simp [F,G,R,R₁,G₁,base] <;> ring
  have hbound (i : Fin 3) : |F x i| ≤ N+2*N*(|x 10|+|x 11|) := by
    rw [hid i]
    calc
      _ ≤ |F (base 0 0) i|+|x 10| * |F (base 1 0) i-F (base 0 0) i|+
          |x 11| * |F (base 0 1) i-F (base 0 0) i| := by
        have hh := abs_add_le
          (F (base 0 0) i+x 10*(F (base 1 0) i-F (base 0 0) i))
          (x 11*(F (base 0 1) i-F (base 0 0) i))
        have hh' := abs_add_le (F (base 0 0) i) (x 10*(F (base 1 0) i-F (base 0 0) i))
        simpa only [abs_mul] using hh.trans (add_le_add hh' le_rfl)
      _ ≤ N+|x 10| *(N+N)+|x 11| *(N+N) := by
        gcongr
        · exact hzero i
        · exact (abs_sub _ _).trans (add_le_add (hten i) (hzero i))
        · exact (abs_sub _ _).trans (add_le_add (heleven i) (hzero i))
      _ = N+2*N*(|x 10|+|x 11|) := by ring
  have hR0 : |F x 0| ≤ N := by simpa [F,base] using hzero 0
  have hP := hbound 1
  have hW := hbound 2
  change |F x 0|+|F x 1|+|F x 2| ≤ _
  linarith

/-- Graph node BNCD-TU, actual third-order remainder estimate
(BNCD-CLOSE §3.6). Known first and second jets control the coefficients;
the third scalar/radius jets remain linear on the right. -/
theorem bncdTU_third_source_bound (Λ m M : ℝ) (hm : 0 < m) (hM : 1 ≤ M) :
    ∃ A > 0, ∃ B > 0, ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 3 Λ D Ω r φ → D ⊆ closure (interior D) →
      (∀ p ∈ D, r p ≠ 0) → ∀ p ∈ D, m ≤ r p →
      (|r p| ≤ M ∧ |Ω p| ≤ M ∧ |partialU D r p| ≤ M ∧ |partialU D φ p| ≤ M ∧
        |partialV D r p| ≤ M ∧ |partialV D φ p| ≤ M ∧
        |partialV D (fun q => Real.log (Ω q)) p| ≤ M ∧
        |partialV D (partialV D r) p| ≤ M ∧ |partialV D (partialV D φ) p| ≤ M ∧
        |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ M) →
      |partialV D (partialV D (fun q => (Λ/2)*Ω q*r q)) p|+
      |partialV D (partialV D (scalarWaveSource D r φ)) p|+
      |partialV D (partialV D (fun q => -partialU D φ q*partialV D φ q+(Λ/2)*Ω q)) p| ≤
        A*(|partialV D (partialV D (partialV D r)) p|+
          |partialV D (partialV D (partialV D φ)) p|)+B := by
  obtain ⟨A,hA,B,hB,hpoly⟩ := bncdTU_third_source_polynomials Λ m M hm hM
  refine ⟨A,hA,B,hB,?_⟩
  intro D Ω r φ hs hcl hr p hp hrp hb
  let x : Fin 12 → ℝ := ![r p,Ω p,partialU D r p,partialU D φ p,
    partialV D r p,partialV D φ p,partialV D (fun q => Real.log (Ω q)) p,
    partialV D (partialV D r) p,partialV D (partialV D φ) p,
    partialV D (partialV D (fun q => Real.log (Ω q))) p,
    partialV D (partialV D (partialV D r)) p,partialV D (partialV D (partialV D φ)) p]
  have hx : ∀ i : Fin 12, i.val < 10 → |x i| ≤ M := by
    intro i hi
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hb
    fin_cases i <;> simp_all [x]
  have hv := hpoly x hx (by simpa [x] using hrp)
  have hid := bncdTU_second_source_identities hs hcl hr hp
  have hfirst := bncdTU_first_source_identities hs hcl hr hp
  have hscalar := bncdTU_scalar_source_first hs hcl hr hp
  dsimp only at hid
  rw [hid.1,hid.2.1,hid.2.2,hfirst.1,hscalar]
  simpa [x,scalarWaveSource] using hv

end CriticalCollapse.BnChainB
