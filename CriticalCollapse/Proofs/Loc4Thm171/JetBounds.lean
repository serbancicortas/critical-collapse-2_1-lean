module

public import CriticalCollapse.Proofs.Loc4Inv163.Main
public import CriticalCollapse.Proofs.ZClass.Z1Z2

@[expose] public section
namespace CriticalCollapse.Loc4Thm171
open Set Filter Topology Abel Loc4 Loc4b GtCt14 Loc4Tame157 Loc4Inv163 Loc4D3 _root_.CriticalCollapse.Inv

/-- Graph node LOC4-THM#limit-regularity: bounds on
all exact-order seminorms give bounds on all recursive coordinate jets. -/
theorem jetDist_of_orderBounds {D : Set (ℝ × ℝ)} (hc : IsCompact D) (hu : UniqueDiffOn ℝ D)
    {C : ℝ} (_hC : 0 ≤ C) : ∀ {n : ℕ} {f : ℝ × ℝ → ℝ},
    ContDiffOn ℝ n f D → (∀ i ≤ n, fieldOrderNorm i D f ≤ C) → JetDist n D f (fun _ => 0) C := by
  intro n
  induction n with
  | zero =>
    intro f hf hb p hp
    simpa [fieldPartial] using (abs_fieldPartial_le_orderNorm hc hu hf hp (fun i => i.elim0)).trans (hb 0 le_rfl)
  | succ n ih =>
    intro f hf hb
    have hh : ∀ d : Bool, JetDist n D (pd D d f) (fun _ => 0) C := by
      intro d
      apply ih (pd_contDiffOn hu hf d)
      intro i hi
      exact (orderNorm_pd_le hc hu (hf.of_le (by exact_mod_cast (by omega : i + 1 ≤ n + 1))) d).trans
        (hb (i + 1) (by omega))
    rw [jetDist_zero_succ]
    refine ⟨?_, hh true, hh false⟩
    intro p hp
    have h0 := abs_fieldPartial_le_orderNorm hc hu (hf.of_le (by norm_num : (0 : WithTop ℕ∞) ≤ ↑(n + 1))) hp (fun i : Fin 0 => i.elim0)
    simpa [fieldPartial] using h0.trans (hb 0 (Nat.zero_le _))

/-- Graph node LOC4-THM#limit-regularity: convergence
of jets implies pointwise convergence of each exact coordinate derivative. -/
theorem uniformJetLimit_fieldPartial {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) :
    ∀ {n : ℕ} {fs : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ},
    (∀ k, ContDiffOn ℝ n (fs k) D) → ContDiffOn ℝ n f D → UniformJetLimit n D fs f →
    ∀ (p : ℝ × ℝ), p ∈ D → ∀ d : Fin n → Fin 2,
      Tendsto (fun k => fieldPartial n D (fs k) p d) atTop (𝓝 (fieldPartial n D f p d)) := by
  intro n
  induction n with
  | zero => intro fs f hfs hf hl p hp d; exact hl.tendsto_at hp
  | succ n ih =>
    intro fs f hfs hf hl p hp d
    have hh : d (Fin.last n) = 0 ∨ d (Fin.last n) = 1 := by omega
    rcases hh with hh | hh
    · have ht := ih (fun k => pd_contDiffOn hu (hfs k) true) (pd_contDiffOn hu hf true)
        (hl.pd true) p hp (Fin.init d)
      convert ht using 1
      · funext k; rw [fieldPartial_succ_right hu (hfs k) hp, hh]; rfl
      · rw [fieldPartial_succ_right hu hf hp, hh]; rfl
    · have ht := ih (fun k => pd_contDiffOn hu (hfs k) false) (pd_contDiffOn hu hf false)
        (hl.pd false) p hp (Fin.init d)
      convert ht using 1
      · funext k; rw [fieldPartial_succ_right hu (hfs k) hp, hh]; rfl
      · rw [fieldPartial_succ_right hu hf hp, hh]; rfl

/-- Graph node LOC4-THM#limit-regularity: an exact-order
seminorm bound passes to a uniform jet limit. -/
theorem orderNorm_le_of_uniformJetLimit {D : Set (ℝ × ℝ)} (hc : IsCompact D)
    (hu : UniqueDiffOn ℝ D) {n : ℕ} {fs : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hfs : ∀ k, ContDiffOn ℝ n (fs k) D) (hf : ContDiffOn ℝ n f D)
    (hl : UniformJetLimit n D fs f) (hb : ∀ k, fieldOrderNorm n D (fs k) ≤ C) :
    fieldOrderNorm n D f ≤ C := by
  apply Loc4D2.fieldOrderNorm_le_of_pointwise _ _ _ _ hC
  intro d p hp
  apply le_of_tendsto (uniformJetLimit_fieldPartial hu hfs hf hl p hp d).abs
  exact Eventually.of_forall fun k => (abs_fieldPartial_le_orderNorm hc hu (hfs k) hp d).trans (hb k)

/-- Graph node LOC4-THM#limit-regularity: convergence
of jets through order n includes convergence through every lower order. -/
theorem uniformJetLimit_mono {D : Set (ℝ × ℝ)} : ∀ {n j : ℕ}, j ≤ n →
    ∀ {fs : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}, UniformJetLimit n D fs f → UniformJetLimit j D fs f := by
  intro n
  induction n with
  | zero =>
    intro j hj fs f h
    have he : j = 0 := by omega
    subst j
    exact h
  | succ n ih =>
    intro j hj fs f h
    cases j with
    | zero => exact h.1
    | succ j => exact ⟨h.1, ih (by omega) h.2.1, ih (by omega) h.2.2⟩

/-- Graph node LOC4-THM#limit-regularity: uniform jet
convergence gives eventual uniform bounds for the jet differences. -/
theorem uniformJetLimit_eventually {D : Set (ℝ × ℝ)} :
    ∀ {n : ℕ} {fs : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}, UniformJetLimit n D fs f →
      ∀ ε > 0, ∀ᶠ k in atTop, JetDist n D (fs k) f ε := by
  intro n
  induction n with
  | zero =>
    intro fs f h ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp h) ε hε] with k hk p hp
    simpa only [Real.dist_eq, abs_sub_comm] using (hk p hp).le
  | succ n ih =>
    intro fs f h ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp h.1) ε hε,
      ih h.2.1 ε hε, ih h.2.2 ε hε] with k hk hU hV
    exact ⟨fun p hp => by simpa only [Real.dist_eq, abs_sub_comm] using (hk p hp).le, hU, hV⟩

/-- Graph node LOC4-THM#limit-regularity: exact-order
seminorms are continuous under uniform convergence of the corresponding jets. -/
theorem orderNorm_tendsto {D : Set (ℝ × ℝ)} (hc : IsCompact D) (hu : UniqueDiffOn ℝ D)
    {n : ℕ} {fs : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hfs : ∀ k, ContDiffOn ℝ n (fs k) D) (hf : ContDiffOn ℝ n f D)
    (hl : UniformJetLimit n D fs f) :
    Tendsto (fun k => fieldOrderNorm n D (fs k)) atTop (𝓝 (fieldOrderNorm n D f)) := by
  have hnon := fieldOrderNorm_nonneg n D f
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [uniformJetLimit_eventually hl (ε / 2) (by positivity)] with k hk
  have hnonk := fieldOrderNorm_nonneg n D (fs k)
  have hb := jetBound_fieldPartial hu ((hfs k).sub hf) (jetDist_sub hu (hfs k) hf hk)
  have hd : ∀ p ∈ D, ∀ d : Fin n → Fin 2,
      |fieldPartial n D (fs k) p d - fieldPartial n D f p d| ≤ ε / 2 := by
    intro p hp d
    have ht := hb p hp d
    have he : fieldPartial n D (fun x => fs k x - f x) p d =
        fieldPartial n D (fs k) p d - fieldPartial n D f p d := by
      unfold fieldPartial
      change (iteratedFDerivWithin ℝ n (fs k - f) D p) _ = _
      rw [iteratedFDerivWithin_sub_apply ((hfs k) p hp) (hf p hp) hu hp]
      rfl
    rwa [he] at ht
  have h1 : fieldOrderNorm n D (fs k) ≤ fieldOrderNorm n D f + ε / 2 := by
    apply Loc4D2.fieldOrderNorm_le_of_pointwise _ _ _ _ (by positivity)
    intro d p hp
    have := hd p hp d
    have := abs_fieldPartial_le_orderNorm hc hu hf hp d
    have ha := abs_sub_le (fieldPartial n D (fs k) p d) (fieldPartial n D f p d) 0
    simp only [sub_zero] at ha
    linarith
  have h2 : fieldOrderNorm n D f ≤ fieldOrderNorm n D (fs k) + ε / 2 := by
    apply Loc4D2.fieldOrderNorm_le_of_pointwise _ _ _ _ (by positivity)
    intro d p hp
    have ht := hd p hp d
    rw [abs_sub_comm] at ht
    have := abs_fieldPartial_le_orderNorm hc hu (hfs k) hp d
    have ha := abs_sub_le (fieldPartial n D f p d) (fieldPartial n D (fs k) p d) 0
    simp only [sub_zero] at ha
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Graph node LOC4-THM#limit-regularity (453): exact
coordinate derivatives of a C^(n+1) function are sqrt(2) C-Lipschitz in the
Euclidean distance when its order-(n+1) seminorm is bounded by C. -/
theorem fieldPartial_lipschitz {D : Set (ℝ × ℝ)} (hc : IsCompact D) (hv : Convex ℝ D)
    (hu : UniqueDiffOn ℝ D) : ∀ {n : ℕ} {f : ℝ × ℝ → ℝ} {C : ℝ},
    ContDiffOn ℝ (n + 1 : ℕ) f D → fieldOrderNorm (n + 1) D f ≤ C →
    ∀ d : Fin n → Fin 2, ∀ x ∈ D, ∀ y ∈ D,
      |fieldPartial n D f x d - fieldPartial n D f y d| ≤ Real.sqrt 2 * C * ZClass.zDist x y := by
  intro n
  induction n with
  | zero =>
    intro f C hf hb d x hx y hy
    apply ZClass.abs_sub_le_of_partials hv (hf.differentiableOn one_ne_zero) _ hx hy
    intro p hp
    constructor
    · have hh := mixed_le_orderNorm hc hu (a := 1) (b := 0) hf hp
      simpa [partialU, partialV] using hh.trans hb
    · have hh := mixed_le_orderNorm hc hu (a := 0) (b := 1) hf hp
      simpa [partialU, partialV] using hh.trans hb
  | succ n ih =>
    intro f C hf hb d x hx y hy
    have hf' : ContDiffOn ℝ (n + 1 : ℕ) f D := hf.of_le (by exact_mod_cast Nat.le_succ (n + 1))
    rw [fieldPartial_succ_right hu hf' hx d, fieldPartial_succ_right hu hf' hy d]
    have hd : d (Fin.last n) = 0 ∨ d (Fin.last n) = 1 := by omega
    rcases hd with hd | hd
    · simp only [hd, coordDir]
      exact ih (pd_contDiffOn hu hf true) ((orderNorm_pd_le hc hu hf true).trans hb) (Fin.init d) x hx y hy
    · simp only [hd, coordDir]
      exact ih (pd_contDiffOn hu hf false) ((orderNorm_pd_le hc hu hf false).trans hb) (Fin.init d) x hx y hy

end CriticalCollapse.Loc4Thm171
