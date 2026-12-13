module

public import Mathlib
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.Reg41b.Sources

@[expose] public section

namespace CriticalCollapse.B0x287

open Set B0 DoubleNull

/-- Graph node B0-SOL#glue-across-C, induction
intermediate: once the differentiated wave equations identify mixed jets from
lower jets, tangential differentiation on a noncharacteristic curve identifies
both pure jets. The jet families are source coordinate partials restricted to C;
the two derivative premises are their ordinary one-variable chain rules along C.
This theorem does not assert the analytic realization of those premises. -/
theorem b0Sol_jetInduction {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {slope : ℝ → ℝ} (hslope : ∀ u ∈ I, slope u ≠ 0)
    {J1 J2 : ℕ → ℕ → ℝ → ℝ}
    (hder1 : ∀ a b : ℕ, ∀ u ∈ I,
      HasDerivWithinAt (J1 a b) (J1 (a + 1) b u + slope u * J1 a (b + 1) u) I u)
    (hder2 : ∀ a b : ℕ, ∀ u ∈ I,
      HasDerivWithinAt (J2 a b) (J2 (a + 1) b u + slope u * J2 a (b + 1) u) I u)
    (h00 : EqOn (J1 0 0) (J2 0 0) I)
    (h10 : EqOn (J1 1 0) (J2 1 0) I)
    (h01 : EqOn (J1 0 1) (J2 0 1) I)
    (hMixed : ∀ N : ℕ, 1 ≤ N →
      (∀ a b : ℕ, a + b ≤ N → EqOn (J1 a b) (J2 a b) I) →
      ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b = N + 1 → EqOn (J1 a b) (J2 a b) I) :
    ∀ a b : ℕ, EqOn (J1 a b) (J2 a b) I := by
  have hfinite : ∀ N a b : ℕ, a + b ≤ N → EqOn (J1 a b) (J2 a b) I := by
    intro N
    induction N with
    | zero =>
      intro a b hab
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst a; subst b
      exact h00
    | succ N ih =>
      intro a b hab
      by_cases hlow : a + b ≤ N
      · exact ih a b hlow
      have hab' : a + b = N + 1 := by omega
      by_cases hN : N = 0
      · subst N
        have ha : a ≤ 1 := by omega
        have hb : b ≤ 1 := by omega
        interval_cases a <;> interval_cases b
        · exact h00
        · exact h01
        · exact h10
        · omega
      have hN1 : 1 ≤ N := by omega
      by_cases ha : a = 0
      · subst a
        have hb : b = N + 1 := by omega
        subst b
        intro u hu
        have he := derivWithin_congr (ih 0 N (by omega)) (ih 0 N (by omega) hu)
        rw [(hder1 0 N u hu).derivWithin (hI u hu),
          (hder2 0 N u hu).derivWithin (hI u hu)] at he
        have hm := hMixed N hN1 ih 1 N (by omega) hN1 (by omega) hu
        apply mul_left_cancel₀ (hslope u hu)
        linarith
      by_cases hb : b = 0
      · subst b
        have ha' : a = N + 1 := by omega
        subst a
        intro u hu
        have he := derivWithin_congr (ih N 0 (by omega)) (ih N 0 (by omega) hu)
        rw [(hder1 N 0 u hu).derivWithin (hI u hu),
          (hder2 N 0 u hu).derivWithin (hI u hu)] at he
        have hm := hMixed N hN1 ih N 1 hN1 (by omega) (by omega) hu
        simp only [zero_add] at he
        rw [hm] at he
        linarith
      exact hMixed N hN1 ih a b (by omega) (by omega) hab'
  intro a b
  exact hfinite (a + b) a b le_rfl

/-- Graph node B0-SOL#glue-across-C: the
within-domain chain rule along C has both null directions with the source slope. -/
theorem glue_curveDerivative {I : Set ℝ} {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {C : ℝ → ℝ} {u a : ℝ}
    (hf : DifferentiableWithinAt ℝ f D (u,C u))
    (hC : HasDerivWithinAt C a I u) (hmap : MapsTo (fun s => (s,C s)) I D) :
    HasDerivWithinAt (fun s => f (s,C s))
      (partialU D f (u,C u) + a * partialV D f (u,C u)) I u := by
  have hg := (hasDerivWithinAt_id u I).prodMk hC
  have hh : HasDerivWithinAt (fun s => f (s,C s))
      (fderivWithin ℝ f D (u,C u) (1,a)) I u :=
    hf.hasFDerivWithinAt.comp_hasDerivWithinAt u hg hmap
  have he : fderivWithin ℝ f D (u,C u) (1,a) =
      partialU D f (u,C u) + a * partialV D f (u,C u) := by
    unfold partialU partialV
    rw [show ((1 : ℝ),a) = ((1 : ℝ),(0 : ℝ)) + a • ((0 : ℝ),(1 : ℝ)) by ext <;> simp]
    simp only [map_add,map_smul,smul_eq_mul]
  rw [he] at hh
  exact hh

/-- Graph node B0-SOL#glue-across-C (L.393-398), actual second-order step:
first-jet matching and mixed-wave-jet matching along a noncharacteristic curve
force both pure second jets to match. All derivatives remain within their own
source domains, including one-sided derivatives at the initial endpoint. -/
theorem glue_secondJets {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {D1 D2 : Set (ℝ × ℝ)} {f1 f2 : ℝ × ℝ → ℝ} {C slope : ℝ → ℝ}
    (hD1 : UniqueDiffOn ℝ D1) (hD2 : UniqueDiffOn ℝ D2)
    (hf1 : ContDiffOn ℝ 2 f1 D1) (hf2 : ContDiffOn ℝ 2 f2 D2)
    (hmap1 : MapsTo (fun u => (u,C u)) I D1)
    (hmap2 : MapsTo (fun u => (u,C u)) I D2)
    (hdense1 : ∀ u ∈ I, (u,C u) ∈ closure (interior D1))
    (hdense2 : ∀ u ∈ I, (u,C u) ∈ closure (interior D2))
    (hC : ∀ u ∈ I, HasDerivWithinAt C (slope u) I u)
    (hslope : ∀ u ∈ I, slope u ≠ 0)
    (hU : EqOn (fun u => partialU D1 f1 (u,C u)) (fun u => partialU D2 f2 (u,C u)) I)
    (hV : EqOn (fun u => partialV D1 f1 (u,C u)) (fun u => partialV D2 f2 (u,C u)) I)
    (hUV : EqOn (fun u => partialU D1 (partialV D1 f1) (u,C u))
      (fun u => partialU D2 (partialV D2 f2) (u,C u)) I) :
    (EqOn (fun u => partialU D1 (partialU D1 f1) (u,C u))
      (fun u => partialU D2 (partialU D2 f2) (u,C u)) I) ∧
    (EqOn (fun u => partialV D1 (partialU D1 f1) (u,C u))
      (fun u => partialV D2 (partialU D2 f2) (u,C u)) I) ∧
    (EqOn (fun u => partialV D1 (partialV D1 f1) (u,C u))
      (fun u => partialV D2 (partialV D2 f2) (u,C u)) I) := by
  have hVU : EqOn (fun u => partialV D1 (partialU D1 f1) (u,C u))
      (fun u => partialV D2 (partialU D2 f2) (u,C u)) I := by
    intro u hu
    change partialV D1 (partialU D1 f1) (u,C u) = partialV D2 (partialU D2 f2) (u,C u)
    exact (partialU_partialV_comm hf1 hD1 (hmap1 hu) (hdense1 u hu)).symm.trans
      ((hUV hu).trans (partialU_partialV_comm hf2 hD2 (hmap2 hu) (hdense2 u hu)))
  refine ⟨?_,hVU,?_⟩
  · intro u hu
    have hd1 := glue_curveDerivative (differentiableWithinAt_partialU hf1 hD1 (hmap1 hu))
      (hC u hu) hmap1
    have hd2 := glue_curveDerivative (differentiableWithinAt_partialU hf2 hD2 (hmap2 hu))
      (hC u hu) hmap2
    have he := derivWithin_congr hU (hU hu)
    rw [hd1.derivWithin (hI u hu),hd2.derivWithin (hI u hu)] at he
    have hm := hVU hu
    dsimp only at hm
    rw [hm] at he
    linarith
  · intro u hu
    have hd1 := glue_curveDerivative (differentiableWithinAt_partialV hf1 hD1 (hmap1 hu))
      (hC u hu) hmap1
    have hd2 := glue_curveDerivative (differentiableWithinAt_partialV hf2 hD2 (hmap2 hu))
      (hC u hu) hmap2
    have he := derivWithin_congr hV (hV hu)
    rw [hd1.derivWithin (hI u hu),hd2.derivWithin (hI u hu)] at he
    have hm := hUV hu
    dsimp only at hm
    rw [hm] at he
    apply mul_left_cancel₀ (hslope u hu)
    linarith

/-- Graph node B0-SOL#glue-across-C: equality
of the C1 physical data makes the three solved wave sources agree on C. This
supplies the mixed part of the actual second-jet step without assuming it. -/
theorem glue_waveSources {I : Set ℝ} {D1 D2 : Set (ℝ × ℝ)} {Λ : ℝ}
    {r1 r2 l1 l2 φ1 φ2 : ℝ × ℝ → ℝ} {C : ℝ → ℝ}
    (hr : EqOn (fun u => r1 (u,C u)) (fun u => r2 (u,C u)) I)
    (hl : EqOn (fun u => l1 (u,C u)) (fun u => l2 (u,C u)) I)
    (hrU : EqOn (fun u => partialU D1 r1 (u,C u)) (fun u => partialU D2 r2 (u,C u)) I)
    (hrV : EqOn (fun u => partialV D1 r1 (u,C u)) (fun u => partialV D2 r2 (u,C u)) I)
    (hφU : EqOn (fun u => partialU D1 φ1 (u,C u)) (fun u => partialU D2 φ2 (u,C u)) I)
    (hφV : EqOn (fun u => partialV D1 φ1 (u,C u)) (fun u => partialV D2 φ2 (u,C u)) I) :
    EqOn (fun u => reg41G D1 r1 φ1 (u,C u)) (fun u => reg41G D2 r2 φ2 (u,C u)) I ∧
    EqOn (fun u => reg41HL D1 Λ l1 φ1 (u,C u)) (fun u => reg41HL D2 Λ l2 φ2 (u,C u)) I ∧
    EqOn (fun u => reg41HR Λ l1 r1 (u,C u)) (fun u => reg41HR Λ l2 r2 (u,C u)) I := by
  refine ⟨?_,?_,?_⟩
  · intro u hu
    simp only [reg41G,hr hu,hrU hu,hrV hu,hφU hu,hφV hu]
  · intro u hu
    simp only [reg41HL,hl hu,hφU hu,hφV hu]
  · intro u hu
    simp only [reg41HR,hl hu,hr hu]

end CriticalCollapse.B0x287
