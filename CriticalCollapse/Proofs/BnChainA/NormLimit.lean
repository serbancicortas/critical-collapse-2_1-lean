module

public import CriticalCollapse.Proofs.BnChainA.JetAlgebra

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology GtCt14 Loc4Thm171 Loc4Inv163 Loc4Tame157 Loc4D3
open _root_.CriticalCollapse.Inv

/-- Graph node BNC09-Rp-LOC#limit-c3, preservation of the original
uniform bound. The literal maximum Ck norm is
continuous under full frozen-jet convergence on the compact carrier. -/
theorem bnc09RpLoc_ckNorm_limit {D : Set (ℝ × ℝ)} (hc : IsCompact D)
    (hu : UniqueDiffOn ℝ D) {k : ℕ} {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hfn : ∀ n, ContDiffOn ℝ k (fn n) D) (hf : ContDiffOn ℝ k f D)
    (hl : UniformJetLimit k D fn f) :
    Tendsto (fun n => fieldCkNorm k D (fn n)) atTop (𝓝 (fieldCkNorm k D f)) := by
  have low : ∀ {n j : ℕ} {a b : ℝ × ℝ → ℝ} {δ : ℝ}, j ≤ n → JetDist n D a b δ → JetDist j D a b δ := by
    intro n
    induction n with
    | zero =>
      intro j a b δ hj h
      have : j=0 := by omega
      subst j
      exact h
    | succ n ih =>
      intro j a b δ hj h
      cases j with
      | zero => exact h.1
      | succ j => exact ⟨h.1,ih (by omega) h.2.1,ih (by omega) h.2.2⟩
  have point {a : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ k a D)
      {j : ℕ} (hj : j ≤ k) (d : Fin j → Fin 2) {p : ℝ × ℝ} (hp : p ∈ D) :
      |fieldPartial j D a p d| ≤ fieldCkNorm k D a :=
    le_csSup (bddAbove_fieldCkSet hc hu ha) ⟨j,hj,d,p,hp,rfl⟩
  have upper {a : ℝ × ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
      (h : ∀ j ≤ k, ∀ d : Fin j → Fin 2, ∀ p ∈ D, |fieldPartial j D a p d| ≤ C) :
      fieldCkNorm k D a ≤ C := by
    apply Real.sSup_le _ hC
    rintro z ⟨j,hj,d,p,hp,rfl⟩
    exact h j hj d p hp
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [uniformJetLimit_eventually hl (δ/2) (by positivity)] with n hn
  have hd (j : ℕ) (hj : j ≤ k) (d : Fin j → Fin 2) (p : ℝ × ℝ) (hp : p ∈ D) :
      |fieldPartial j D (fn n) p d-fieldPartial j D f p d| ≤ δ/2 := by
    have hfnj : ContDiffOn ℝ j (fn n) D := (hfn n).of_le (by exact_mod_cast hj)
    have hfj : ContDiffOn ℝ j f D := hf.of_le (by exact_mod_cast hj)
    have hh := jetBound_fieldPartial hu (hfnj.sub hfj) (jetDist_sub hu hfnj hfj (low hj hn)) p hp d
    have he : fieldPartial j D (fun p => fn n p-f p) p d=
        fieldPartial j D (fn n) p d-fieldPartial j D f p d := by
      unfold fieldPartial
      change (iteratedFDerivWithin ℝ j (fn n-f) D p) _ = _
      rw [iteratedFDerivWithin_sub_apply (hfnj p hp) (hfj p hp) hu hp]
      rfl
    rwa [he] at hh
  have h1 : fieldCkNorm k D (fn n) ≤ fieldCkNorm k D f+δ/2 := by
    apply upper (by linarith [fieldCkNorm_nonneg k D f])
    intro j hj d p hp
    have ha := abs_sub_le (fieldPartial j D (fn n) p d) (fieldPartial j D f p d) 0
    simp only [sub_zero] at ha
    linarith [hd j hj d p hp,point hf hj d hp]
  have h2 : fieldCkNorm k D f ≤ fieldCkNorm k D (fn n)+δ/2 := by
    apply upper (by linarith [fieldCkNorm_nonneg k D (fn n)])
    intro j hj d p hp
    have ha := abs_sub_le (fieldPartial j D f p d) (fieldPartial j D (fn n) p d) 0
    simp only [sub_zero] at ha
    have hh := hd j hj d p hp
    rw [abs_sub_comm] at hh
    linarith [point (hfn n) hj d hp]
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end CriticalCollapse.BnChainA
