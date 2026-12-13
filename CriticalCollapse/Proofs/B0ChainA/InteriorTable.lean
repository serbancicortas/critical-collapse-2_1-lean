module

public import CriticalCollapse.Proofs.B0ChainA.TraceRows

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set B0 Elem

/-- Graph node B0-HYP51 (BRANCH-ZERO L.124-138,L.197-200): transfer
ALL quantitative interior rows to the SAME REG41 extension, with the original
coefficient. Every finite coordinate derivative is transported on its actual
within-domain carrier; no quantitative assumption on the extension is added. -/
theorem hyp51_interior_table_transfer {n : ℕ} {Λ uIn C_I : ℝ}
    {ΩV rV φV Ω r φ : ℝ × ℝ → ℝ}
    (hV : IsDoubleNullSolution 3 Λ (toUV n '' B0.regionII n Λ uIn) ΩV rV φV)
    (hD : IsDoubleNullSolution 3 Λ
      (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) Ω r φ)
    (eO : EqOn ΩV Ω (toUV n '' B0.regionII n Λ uIn))
    (eR : EqOn rV r (toUV n '' B0.regionII n Λ uIn))
    (eP : EqOn φV φ (toUV n '' B0.regionII n Λ uIn))
    (hrows :
      let RV := toUV n '' B0.regionII n Λ uIn
      let q := b0c n ^ 2
      let N : ℝ := n
      let l : ℝ × ℝ → ℝ := fun p => Real.log (ΩV p)
      let dU := partialU RV
      let dV := partialV RV
      let uC : ℝ → ℝ := fun V => uCurve (b0c n) Λ (-|V| ^ (2 * n))
      ∀ p ∈ RV,
        C_I⁻¹* |p.1| ≤ rV p ∧ rV p ≤ C_I* |p.1| ∧
        C_I⁻¹*(|p.1|^(q+2)+|p.2|^(2*N-1)) ≤ dV rV p ∧
        dV rV p ≤ C_I*(|p.1|^(q+2)+|p.2|^(2*N-1)) ∧
        C_I⁻¹* |p.1|^q ≤ ΩV p ∧ ΩV p ≤ C_I* |p.1|^q ∧
        |dU φV p-b0c n/(|p.1|)| ≤ C_I* |p.1|^(1-b0alpha n) ∧
        |dU l p| ≤ C_I* |p.1|^(-1 : ℝ) ∧
        |rV p - -p.1/2| ≤ C_I* |p.1|^(q+2) ∧
        |dU rV p+1/2| ≤ C_I* |p.1|^2 ∧
        |dU (dU rV) p| ≤ C_I* |p.1| ∧
        |dU (dU (dV rV)) p| ≤ C_I* |p.1|^q ∧
        |dV φV p| ≤ C_I * (|p.2| ^ (N-1) * |p.1| ^ (-(1/2) : ℝ) + |p.1| ^ (q+1)) ∧
        |dU (dV φV) p| ≤ C_I * (|p.2| ^ (N-1) * |p.1| ^ (-(3/2) : ℝ) + |p.1| ^ q) ∧
        |dV l p| ≤ C_I * (|p.1| ^ (q+1) + |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ)) ∧
        |dV (dV rV) p| ≤ C_I * (|p.1| ^ (2*q+3) +
          |p.1| ^ (q+2) * |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (2*N-2)) ∧
        |Real.sqrt (rV p) * dV (dV φV) p| ≤ C_I * (|p.2| ^ (N-2) + |p.1| ^ (2*q+5/2)) ∧
        |dU (dV (dV φV)) p| ≤ C_I * (|p.1| ^ (-(3/2) : ℝ) * |p.2| ^ (N-2) + |p.1| ^ (2*q+1)) ∧
        |dU (dV l) p| ≤ C_I * (|p.1| ^ q + |p.2| ^ (N-1) * |p.1| ^ (-(3/2) : ℝ)) ∧
        |dV (dV l) p| ≤ C_I * (|p.1| ^ (2*q+2) + |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ)) ∧
        |dU (dV (dV rV)) p| ≤ C_I * (|p.1| ^ (2*q+2) +
          |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ) * |p.1| ^ (q+1)) ∧
        |dV (dV (dV rV)) p| ≤ C_I * (|p.1| ^ (3*q+4) +
          |p.1| ^ (q+2) * |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (2*N-3)) ∧
        |Real.sqrt (rV p) * dV (dV (dV φV)) p| ≤ C_I * (|p.1| ^ (3*q+7/2) + |p.2| ^ (N-3) +
          |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) * |p.1| ^ (q+3/2)) ∧
        |dV (dV (dV l)) p| ≤ C_I * (|p.1| ^ (3*q+3) +
          |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (N-3) * |p.1| ^ (-(1/2) : ℝ)) ∧
        |dV (dV (dV (dV rV))) p| ≤ C_I * (|p.1| ^ (4*q+5) +
          |p.1| ^ (q+2) * |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (N-3))) :
    let RV := toUV n '' B0.regionII n Λ uIn
    let D := RV ∪ coneC0minus uIn
    let q := b0c n ^ 2
    let N : ℝ := n
    let l : ℝ × ℝ → ℝ := fun p => Real.log (Ω p)
    let dU := partialU D
    let dV := partialV D
    let uC : ℝ → ℝ := fun V => uCurve (b0c n) Λ (-|V| ^ (2 * n))
    ∀ p ∈ RV,
        C_I⁻¹* |p.1| ≤ r p ∧ r p ≤ C_I* |p.1| ∧
        C_I⁻¹*(|p.1|^(q+2)+|p.2|^(2*N-1)) ≤ dV r p ∧
        dV r p ≤ C_I*(|p.1|^(q+2)+|p.2|^(2*N-1)) ∧
        C_I⁻¹* |p.1|^q ≤ Ω p ∧ Ω p ≤ C_I* |p.1|^q ∧
        |dU φ p-b0c n/(|p.1|)| ≤ C_I* |p.1|^(1-b0alpha n) ∧
        |dU l p| ≤ C_I* |p.1|^(-1 : ℝ) ∧
        |r p - -p.1/2| ≤ C_I* |p.1|^(q+2) ∧
        |dU r p+1/2| ≤ C_I* |p.1|^2 ∧
        |dU (dU r) p| ≤ C_I* |p.1| ∧
        |dU (dU (dV r)) p| ≤ C_I* |p.1|^q ∧
        |dV φ p| ≤ C_I * (|p.2| ^ (N-1) * |p.1| ^ (-(1/2) : ℝ) + |p.1| ^ (q+1)) ∧
        |dU (dV φ) p| ≤ C_I * (|p.2| ^ (N-1) * |p.1| ^ (-(3/2) : ℝ) + |p.1| ^ q) ∧
        |dV l p| ≤ C_I * (|p.1| ^ (q+1) + |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ)) ∧
        |dV (dV r) p| ≤ C_I * (|p.1| ^ (2*q+3) +
          |p.1| ^ (q+2) * |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (2*N-2)) ∧
        |Real.sqrt (r p) * dV (dV φ) p| ≤ C_I * (|p.2| ^ (N-2) + |p.1| ^ (2*q+5/2)) ∧
        |dU (dV (dV φ)) p| ≤ C_I * (|p.1| ^ (-(3/2) : ℝ) * |p.2| ^ (N-2) + |p.1| ^ (2*q+1)) ∧
        |dU (dV l) p| ≤ C_I * (|p.1| ^ q + |p.2| ^ (N-1) * |p.1| ^ (-(3/2) : ℝ)) ∧
        |dV (dV l) p| ≤ C_I * (|p.1| ^ (2*q+2) + |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ)) ∧
        |dU (dV (dV r)) p| ≤ C_I * (|p.1| ^ (2*q+2) +
          |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ) * |p.1| ^ (q+1)) ∧
        |dV (dV (dV r)) p| ≤ C_I * (|p.1| ^ (3*q+4) +
          |p.1| ^ (q+2) * |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (2*N-3)) ∧
        |Real.sqrt (r p) * dV (dV (dV φ)) p| ≤ C_I * (|p.1| ^ (3*q+7/2) + |p.2| ^ (N-3) +
          |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) * |p.1| ^ (q+3/2)) ∧
        |dV (dV (dV l)) p| ≤ C_I * (|p.1| ^ (3*q+3) +
          |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (N-3) * |p.1| ^ (-(1/2) : ℝ)) ∧
        |dV (dV (dV (dV r))) p| ≤ C_I * (|p.1| ^ (4*q+5) +
          |p.1| ^ (q+2) * |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (N-3)) := by
  dsimp only at hrows ⊢
  let RV := toUV n '' B0.regionII n Λ uIn
  let D := RV ∪ coneC0minus uIn
  let lV : ℝ × ℝ → ℝ := fun p => Real.log (ΩV p)
  let l : ℝ × ℝ → ℝ := fun p => Real.log (Ω p)
  have hlV : ContDiffOn ℝ 3 lV RV :=
    hV.2.2.1.log (fun p hp => (hV.2.2.2.2.2.1 p hp).ne')
  have hl : ContDiffOn ℝ 3 l D :=
    hD.2.2.1.log (fun p hp => (hD.2.2.2.2.2.1 p hp).ne')
  have el : EqOn lV l RV := fun p hp => congrArg Real.log (eO hp)
  have word {N j : ℕ} {f g : ℝ × ℝ → ℝ}
      (hf : ContDiffOn ℝ N f RV) (hg : ContDiffOn ℝ N g D)
      (he : EqOn f g RV) (hj : j ≤ N) (w : Fin j → Bool) :
      EqOn (reg41Word RV j w f) (reg41Word D j w g) RV :=
    hyp51_word_restrict hV.2.1 hD.2.1 subset_union_left hf hg he hj w
  intro p hp
  have pu : partialU RV (φV) p = partialU D (φ) p :=
    word hV.2.2.2.2.1 hD.2.2.2.2.1 eP (by norm_num) ![true] hp
  have pv : partialV RV (φV) p = partialV D (φ) p :=
    word hV.2.2.2.2.1 hD.2.2.2.2.1 eP (by norm_num) ![false] hp
  have puv : partialU RV (partialV RV (φV)) p = partialU D (partialV D (φ)) p :=
    word hV.2.2.2.2.1 hD.2.2.2.2.1 eP (by norm_num) ![true,false] hp
  have pvv : partialV RV (partialV RV (φV)) p = partialV D (partialV D (φ)) p :=
    word hV.2.2.2.2.1 hD.2.2.2.2.1 eP (by norm_num) ![false,false] hp
  have puvv : partialU RV (partialV RV (partialV RV (φV))) p = partialU D (partialV D (partialV D (φ))) p :=
    word hV.2.2.2.2.1 hD.2.2.2.2.1 eP (by norm_num) ![true,false,false] hp
  have pvvv : partialV RV (partialV RV (partialV RV (φV))) p = partialV D (partialV D (partialV D (φ))) p :=
    word hV.2.2.2.2.1 hD.2.2.2.2.1 eP (by norm_num) ![false,false,false] hp
  have lu : partialU RV (lV) p = partialU D (l) p :=
    word hlV hl el (by norm_num) ![true] hp
  have lv : partialV RV (lV) p = partialV D (l) p :=
    word hlV hl el (by norm_num) ![false] hp
  have luv : partialU RV (partialV RV (lV)) p = partialU D (partialV D (l)) p :=
    word hlV hl el (by norm_num) ![true,false] hp
  have lvv : partialV RV (partialV RV (lV)) p = partialV D (partialV D (l)) p :=
    word hlV hl el (by norm_num) ![false,false] hp
  have luvv : partialU RV (partialV RV (partialV RV (lV))) p = partialU D (partialV D (partialV D (l))) p :=
    word hlV hl el (by norm_num) ![true,false,false] hp
  have lvvv : partialV RV (partialV RV (partialV RV (lV))) p = partialV D (partialV D (partialV D (l))) p :=
    word hlV hl el (by norm_num) ![false,false,false] hp
  have ru : partialU RV (rV) p = partialU D (r) p :=
    word hV.2.2.2.1 hD.2.2.2.1 eR (by norm_num) ![true] hp
  have rv : partialV RV (rV) p = partialV D (r) p :=
    word hV.2.2.2.1 hD.2.2.2.1 eR (by norm_num) ![false] hp
  have ruv : partialU RV (partialV RV (rV)) p = partialU D (partialV D (r)) p :=
    word hV.2.2.2.1 hD.2.2.2.1 eR (by norm_num) ![true,false] hp
  have rvv : partialV RV (partialV RV (rV)) p = partialV D (partialV D (r)) p :=
    word hV.2.2.2.1 hD.2.2.2.1 eR (by norm_num) ![false,false] hp
  have ruvv : partialU RV (partialV RV (partialV RV (rV))) p = partialU D (partialV D (partialV D (r))) p :=
    word hV.2.2.2.1 hD.2.2.2.1 eR (by norm_num) ![true,false,false] hp
  have rvvv : partialV RV (partialV RV (partialV RV (rV))) p = partialV D (partialV D (partialV D (r))) p :=
    word hV.2.2.2.1 hD.2.2.2.1 eR (by norm_num) ![false,false,false] hp
  have ruu : partialU RV (partialU RV (rV)) p = partialU D (partialU D (r)) p :=
    word hV.2.2.2.1 hD.2.2.2.1 eR (by norm_num) ![true,true] hp
  have ruuv : partialU RV (partialU RV (partialV RV (rV))) p = partialU D (partialU D (partialV D (r))) p :=
    word hV.2.2.2.1 hD.2.2.2.1 eR (by norm_num) ![true,true,false] hp
  have rvvvv : partialV RV (partialV RV (partialV RV (partialV RV (rV)))) p = partialV D (partialV D (partialV D (partialV D (r)))) p :=
    word hV.2.2.2.1 hD.2.2.2.1 eR (by norm_num) ![false,false,false,false] hp
  have hh := hrows p hp
  dsimp only [RV,D,lV,l] at pu pv puv pvv puvv pvvv lu lv luv lvv luvv lvvv ru rv ruv rvv ruvv rvvv ruu ruuv rvvvv
  simpa only [← eO hp, ← eR hp, ← pu, ← pv, ← puv, ← pvv, ← puvv, ← pvvv, ← lu, ← lv, ← luv, ← lvv, ← luvv, ← lvvv, ← ru, ← rv, ← ruv, ← rvv, ← ruvv, ← rvvv, ← ruu, ← ruuv, ← rvvvv] using hh

end CriticalCollapse.B0ChainA
