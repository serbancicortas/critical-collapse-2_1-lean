module

public import CriticalCollapse.Proofs.Model2.DiffeoOf
public import CriticalCollapse.Proofs.DoubleNull.GT32
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
namespace CriticalCollapse.FrontierGT

open Set DoubleNull

/-- Graph node GT-CONT-DM6. Positive continuous
within-interval Jacobians have positive lower and finite upper bounds on
the closed interval, and control distances from every centre label. -/
theorem gtContDm6_compactJacobian {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f (Icc a b))
    (hpos : ∀ t ∈ Icc a b, 0 < derivWithin f (Icc a b) t) :
    ∃ lo > 0, ∃ hi > 0,
      (∀ t ∈ Icc a b, lo ≤ derivWithin f (Icc a b) t ∧ derivWithin f (Icc a b) t ≤ hi) ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
        lo*(y-x) ≤ f y-f x ∧ f y-f x ≤ hi*(y-x) := by
  let J := Icc a b
  have hJ := uniqueDiffOn_Icc hab
  have hc := (hf.derivWithin (m := 3) hJ (by norm_num)).continuousOn
  have hn : J.Nonempty := nonempty_Icc.mpr hab.le
  obtain ⟨l,hl,hl'⟩ := isCompact_Icc.exists_isMinOn hn hc
  obtain ⟨h,hh,hh'⟩ := isCompact_Icc.exists_isMaxOn hn hc
  refine ⟨_,hpos l hl,_,hpos h hh,fun t ht => ⟨hl' ht,hh' ht⟩,?_⟩
  intro x hx y hy hxy
  rcases hxy.lt_or_eq with hxy | rfl
  · have hs : Icc x y ⊆ J := Icc_subset_Icc hx.1 hy.2
    have ho : Ioo x y ⊆ J := Ioo_subset_Icc_self.trans hs
    obtain ⟨t,ht,hM⟩ := exists_deriv_eq_slope f hxy (hf.continuousOn.mono hs)
      ((hf.differentiableOn (by norm_num)).mono ho)
    have hDer : derivWithin f J t = deriv f t :=
      ((hf.differentiableOn (by norm_num)).mono ho t ht).differentiableAt
        (Ioo_mem_nhds ht.1 ht.2) |>.derivWithin (hJ t (ho ht))
    rw [← hDer] at hM
    have hWidth := sub_pos.mpr hxy
    have hLow : derivWithin f J l ≤ derivWithin f J t := hl' (ho ht)
    have hHigh : derivWithin f J t ≤ derivWithin f J h := hh' (ho ht)
    rw [hM] at hLow hHigh
    exact ⟨(le_div_iff₀ hWidth).mp hLow, (div_le_iff₀ hWidth).mp hHigh⟩
  · simp

/-- Graph node GT-CONT-DM6. A positive C4
coordinate on a nondegenerate closed interval gives a closed C4
diffeomorphism onto its exact endpoint interval. -/
theorem gtContDm6_closedChart {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f (Icc a b))
    (hpos : ∀ t ∈ Icc a b, 0 < derivWithin f (Icc a b) t) :
    IsIncrDiffeoOn 4 f (Function.invFunOn f (Icc a b)) (Icc a b) (Icc (f a) (f b)) := by
  have hd := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show (Icc a b).Nontrivial from ⟨a,left_mem_Icc.mpr hab.le,b,right_mem_Icc.mpr hab.le,hab.ne⟩)
    hf (by norm_num) hpos
  rw [hf.continuousOn.image_Icc_of_monotoneOn hab.le hd.strictMonoOn.monotoneOn] at hd
  exact hd

/-- Graph node GT-CONT-DM6. For two outgoing
coordinates sharing a physical interval, both continuation bounds transfer
at each point with the corresponding centre line and lapse Jacobian. -/
theorem gtContDm6_transfer {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f (Icc a b)) (hg : ContDiffOn ℝ 4 g (Icc a b))
    (hfp : ∀ V ∈ Icc a b, 0 < derivWithin f (Icc a b) V)
    (hgp : ∀ V ∈ Icc a b, 0 < derivWithin g (Icc a b) V) :
    ∃ C > 0, ∃ K > 0, ∀ Vc ∈ Icc a b, ∀ V ∈ Icc a b, Vc ≤ V →
      ∀ (radius lapse c M : ℝ), 0 ≤ c → 0 ≤ M →
      c*(f V-f Vc) ≤ radius → lapse/derivWithin f (Icc a b) V ≤ M →
      (c*C)*(g V-g Vc) ≤ radius ∧ lapse/derivWithin g (Icc a b) V ≤ M*K := by
  obtain ⟨lf,hlf,uf,huf,hfJ,hfD⟩ := gtContDm6_compactJacobian hab hf hfp
  obtain ⟨lg,hlg,ug,hug,hgJ,hgD⟩ := gtContDm6_compactJacobian hab hg hgp
  refine ⟨lf/ug,div_pos hlf hug,uf/lg,div_pos huf hlg,?_⟩
  intro Vc hVc V hV hCV radius lapse c M hc hM hB1 hB2
  constructor
  · calc
      _ ≤ (c*(lf/ug))*(ug*(V-Vc)) :=
        mul_le_mul_of_nonneg_left (hgD Vc hVc V hV hCV).2 (by positivity)
      _ = c*(lf*(V-Vc)) := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hfD Vc hVc V hV hCV).1 hc).trans hB1
  · apply (div_le_iff₀ (hgp V hV)).mpr
    calc
      lapse ≤ M*derivWithin f (Icc a b) V := (div_le_iff₀ (hfp V hV)).mp hB2
      _ ≤ M*uf := mul_le_mul_of_nonneg_left (hfJ V hV).2 hM
      _ = (M*(uf/lg))*lg := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hgJ V hV).1 (by positivity)


/-- Graph node GT-CONT-DM6. GT-32 applies to
the literal outgoing change of chart. The lapse and outgoing radius
partial acquire the same inverse within-interval Jacobian. -/
theorem gtContDm6_chartCovariance {Λ : ℝ} {f fi : ℝ → ℝ} {I I' : Set ℝ}
    (hf : IsIncrDiffeoOn 4 f fi I I')
    {D : Set (ℝ × ℝ)} (hD : D ⊆ (univ : Set ℝ) ×ˢ I)
    {Ω r φ : ℝ × ℝ → ℝ} :
    let T := fun p : ℝ × ℝ => (p.1,f p.2)
    let D' := T '' D
    let Ω' := fun p : ℝ × ℝ => Ω (p.1,fi p.2)*derivWithin fi I' p.2
    let r' := fun p : ℝ × ℝ => r (p.1,fi p.2)
    let φ' := fun p : ℝ × ℝ => φ (p.1,fi p.2)
    (IsDoubleNullSolution 3 Λ D' Ω' r' φ' ↔ IsDoubleNullSolution 3 Λ D Ω r φ) ∧
    (IsDoubleNullSolution 3 Λ D Ω r φ → ∀ p ∈ D,
      Ω' (T p) = Ω p/derivWithin f I p.2 ∧
      partialV D' r' (T p) = partialV D r p/derivWithin f I p.2) := by
  intro T D' Ω' r' φ'
  have hid : IsIncrDiffeoOn 4 id id (univ : Set ℝ) univ :=
    ⟨ordConnected_univ,ordConnected_univ,nontrivial_univ,
      fun _ _ => mem_univ _,fun _ _ => mem_univ _,fun _ _ => rfl,fun _ _ => rfl,
      contDiffOn_id,contDiffOn_id,strictMono_id.strictMonoOn _⟩
  let hReparam : IsNullReparam 4 id id f fi univ univ I I' D D' :=
    ⟨hid,hf,hD,rfl⟩
  have hinv (p : ℝ × ℝ) (hp : p ∈ D) : fi (f p.2) = p.2 :=
    hf.leftInvOn (hD hp).2
  have hJac (p : ℝ × ℝ) (hp : p ∈ D) :
      derivWithin fi I' (f p.2) = (derivWithin f I p.2)⁻¹ := by
    rw [hf.derivWithin_inv_eq (by norm_num) (hf.mapsTo (hD hp).2),hinv p hp]
  have hr (p : ℝ × ℝ) (hp : p ∈ D) : r' (p.1,f p.2) = r p := by
    simp only [r',hinv p hp]
  have hφ (p : ℝ × ℝ) (hp : p ∈ D) : φ' (p.1,f p.2) = φ p := by
    simp only [φ',hinv p hp]
  have hΩ (p : ℝ × ℝ) (hp : p ∈ D) : Ω' (p.1,f p.2) = Ω p/derivWithin f I p.2 := by
    simp only [Ω',hinv p hp,hJac p hp,div_eq_mul_inv]
  have hNormalized (p : ℝ × ℝ) (hp : p ∈ D) :
      Ω' (id p.1,f p.2) = Ω p/(derivWithin id univ p.1*derivWithin f I p.2) := by
    simpa only [id_eq,derivWithin_univ,deriv_id,one_mul] using hΩ p hp
  have hEq := gt32_nullReparamCovariance (k := 3) (Λ := Λ) hid hf hD
    (show D' = (fun p : ℝ × ℝ => (id p.1,f p.2)) '' D from rfl) hr hφ hNormalized
  refine ⟨hEq.1,?_⟩
  intro hs p hp
  have hV := (partials_r_of_reparam (k := 3) hReparam (by norm_num) hs.2.1
    (hs.2.2.2.1.of_le (by norm_num)) hr hp).2
  exact ⟨hΩ p hp,by simpa only [T,id_eq,hJac p hp,div_eq_inv_mul] using hV⟩

end CriticalCollapse.FrontierGT
