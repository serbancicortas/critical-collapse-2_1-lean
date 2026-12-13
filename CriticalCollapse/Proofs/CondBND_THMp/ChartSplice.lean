module

public import CriticalCollapse.Proofs.B0ChainA.GluePasting
public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate
public import CriticalCollapse.Proofs.BnChainB.Gauge

@[expose] public section

namespace CriticalCollapse.Cond

open Set Function DoubleNull BnChainA BnChainB

set_option autoImplicit false

/-- Junction data through order four give a closed increasing diffeomorphism
by pasting two increasing coordinate functions at their shared endpoint. -/
theorem bndThmp_splice_increasing {a t b : ℝ} {f g : ℝ → ℝ}
    (hat : a < t) (htb : t < b)
    (hf : ContDiffOn ℝ 4 f (Icc a t)) (hg : ContDiffOn ℝ 4 g (Icc t b))
    (hfp : ∀ x ∈ Icc a t, 0 < derivWithin f (Icc a t) x)
    (hgp : ∀ x ∈ Icc t b, 0 < derivWithin g (Icc t b) x)
    (hj : ∀ j ≤ 4, iteratedDerivWithin j f (Icc a t) t =
      iteratedDerivWithin j g (Icc t b) t) :
    let F := fun x => if x ≤ t then f x else g x
    EqOn F f (Icc a t) ∧ EqOn F g (Icc t b) ∧
    IsIncrDiffeoOn 4 F (invFunOn F (Icc a b)) (Icc a b) (Icc (f a) (g b)) := by
  intro F
  have he : f t = g t := by simpa using hj 0 (by decide)
  have hl : EqOn F f (Icc a t) := fun _ hx => ite_eq_left hx.2
  have hr : EqOn F g (Icc t b) := by
    intro x hx
    by_cases h : x ≤ t
    · have hxt : x = t := le_antisymm h hx.1
      subst x
      exact (ite_eq_left le_rfl).trans he
    · exact ite_eq_right h
  have hunion : Icc a t ∪ Icc t b = Icc a b := Icc_union_Icc_eq_Icc hat.le htb.le
  have hcl : ContDiffOn ℝ 4 F (Icc a b) := by
    rw [← hunion]
    apply B0ChainA.glue_contDiffOn_union (uniqueDiffOn_Icc hat) (uniqueDiffOn_Icc htb)
      (fun x _ hx => by simpa only [isClosed_Icc.closure_eq] using hx)
      (fun x _ hx => by simpa only [isClosed_Icc.closure_eq] using hx) 4
      (hf.congr hl) (hg.congr hr)
    intro x hx hx' j hj'
    have hxt : x = t := le_antisymm hx.2 hx'.1
    subst x
    rw [iteratedFDerivWithin_congr hl hx, iteratedFDerivWithin_congr hr hx']
    simp only [iteratedFDerivWithin_eq_equiv_comp, Function.comp_apply, hj j hj']
  have hp (x : ℝ) (hx : x ∈ Icc a b) : 0 < derivWithin F (Icc a b) x := by
    have hd := hcl.differentiableOn (by norm_num) x hx
    by_cases h : x ≤ t
    · have hx' : x ∈ Icc a t := ⟨hx.1,h⟩
      rw [← derivWithin_subset (Icc_subset_Icc_right htb.le) (uniqueDiffOn_Icc hat x hx') hd,
        derivWithin_congr hl (hl hx')]
      exact hfp x hx'
    · have hx' : x ∈ Icc t b := ⟨(lt_of_not_ge h).le,hx.2⟩
      rw [← derivWithin_subset (Icc_subset_Icc_left hat.le) (uniqueDiffOn_Icc htb x hx') hd,
        derivWithin_congr hr (hr hx')]
      exact hgp x hx'
  have hchart := (bnc01_compact_diffeomorphism (hat.trans htb) hcl hp).1
  rw [hl ⟨le_rfl,hat.le⟩, hr ⟨htb.le,le_rfl⟩] at hchart
  exact ⟨hl,hr,hchart⟩

/-- The radius polynomial that has the normalized vertex jets through order
four. Its derivative is positive on the whole line for negative Λ. -/
noncomputable def bndThmp_vertex_radius (Λ t v : ℝ) : ℝ :=
  (v - t) / 2 - Λ * (v - t) ^ 3 / 24

theorem bndThmp_vertex_radius_hasDeriv (Λ t x : ℝ) :
    HasDerivAt (bndThmp_vertex_radius Λ t) (1 / 2 - Λ * (x - t) ^ 2 / 8) x := by
  have hx : HasDerivAt (fun v : ℝ => v - t) 1 x := (hasDerivAt_id x).sub_const t
  have h := (hx.div_const 2).sub (((hx.pow 3).const_mul Λ).div_const 24)
  unfold bndThmp_vertex_radius
  convert h using 1 <;> first | rfl | ring

theorem bndThmp_vertex_radius_jets {Λ t a : ℝ} (hat : a < t) :
    let f := bndThmp_vertex_radius Λ t
    let I := Icc a t
    f t = 0 ∧
    iteratedDerivWithin 1 f I t = 1 / 2 ∧
    iteratedDerivWithin 2 f I t = 0 ∧
    iteratedDerivWithin 3 f I t = -Λ / 4 ∧
    iteratedDerivWithin 4 f I t = 0 := by
  intro f I
  let f₁ (v : ℝ) := 1 / 2 - Λ * (v - t) ^ 2 / 8
  let f₂ (v : ℝ) := -Λ * (v - t) / 4
  let f₃ (_ : ℝ) := -Λ / 4
  have hstep {j : ℕ} {g dg : ℝ → ℝ}
      (he : EqOn (iteratedDerivWithin j f I) g I) (hd : ∀ x ∈ I, HasDerivAt g (dg x) x) :
      EqOn (iteratedDerivWithin (j + 1) f I) dg I := by
    intro x hx
    rw [iteratedDerivWithin_succ, derivWithin_congr he (he hx)]
    exact (hd x hx).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hat x hx)
  have h₁ : EqOn (iteratedDerivWithin 1 f I) f₁ I :=
    hstep (j := 0) (fun _ _ => rfl) (fun x _ => bndThmp_vertex_radius_hasDeriv Λ t x)
  have h₂ : EqOn (iteratedDerivWithin 2 f I) f₂ I := hstep h₁ (by
    intro x _
    have hx : HasDerivAt (fun v : ℝ => v - t) 1 x := (hasDerivAt_id x).sub_const t
    have h := (hasDerivAt_const x (1 / 2 : ℝ)).sub (((hx.pow 2).const_mul Λ).div_const 8)
    convert h using 1 <;> first | rfl | ring)
  have h₃ : EqOn (iteratedDerivWithin 3 f I) f₃ I := hstep h₂ (by
    intro x _
    simpa only [f₂,f₃,id_eq,mul_one] using
      ((((hasDerivAt_id x).sub_const t).const_mul (-Λ)).div_const 4))
  have h₄ : EqOn (iteratedDerivWithin 4 f I) (fun _ => 0) I :=
    hstep h₃ (fun x _ => hasDerivAt_const x (-Λ / 4))
  have ht : t ∈ I := ⟨hat.le,le_rfl⟩
  exact ⟨by simp [f,bndThmp_vertex_radius], by simpa [f₁] using h₁ ht,
    by simpa [f₂] using h₂ ht, h₃ ht,h₄ ht⟩

/-- A pair of outgoing radius profiles with normalized vertex jets and the
same terminal radius defines a common outgoing chart. The chart fixes the
centre interval and intertwines the two outgoing profiles on the top edge. -/
theorem bndThmp_chart_from_top_radius {Λ a t b B : ℝ}
    {r R : ℝ → ℝ} (hΛ : Λ < 0) (hat : a < t) (htb : t < b) (htB : t < B)
    (hr : ContDiffOn ℝ 4 r (Icc t b)) (hR : ContDiffOn ℝ 4 R (Icc t B))
    (hrp : ∀ x ∈ Icc t b, 0 < derivWithin r (Icc t b) x)
    (hRp : ∀ x ∈ Icc t B, 0 < derivWithin R (Icc t B) x)
    (hmatch : r b = R B)
    (hrj : r t = 0 ∧ iteratedDerivWithin 1 r (Icc t b) t = 1 / 2 ∧
      iteratedDerivWithin 2 r (Icc t b) t = 0 ∧
      iteratedDerivWithin 3 r (Icc t b) t = -Λ / 4 ∧
      iteratedDerivWithin 4 r (Icc t b) t = 0)
    (hRj : R t = 0 ∧ iteratedDerivWithin 1 R (Icc t B) t = 1 / 2 ∧
      iteratedDerivWithin 2 R (Icc t B) t = 0 ∧
      iteratedDerivWithin 3 R (Icc t B) t = -Λ / 4 ∧
      iteratedDerivWithin 4 R (Icc t B) t = 0) :
    ∃ H G : ℝ → ℝ, IsIncrDiffeoOn 4 H G (Icc a b) (Icc a B) ∧
      EqOn H id (Icc a t) ∧ MapsTo H (Icc t b) (Icc t B) ∧
      EqOn (R ∘ H) r (Icc t b) := by
  let f := bndThmp_vertex_radius Λ t
  let P := fun x => if x ≤ t then f x else r x
  let Q := fun x => if x ≤ t then f x else R x
  let P' := invFunOn P (Icc a b)
  let Q' := invFunOn Q (Icc a B)
  have hf : ContDiffOn ℝ 4 f (Icc a t) := by
    unfold f bndThmp_vertex_radius
    fun_prop
  have hfp (x : ℝ) (hx : x ∈ Icc a t) : 0 < derivWithin f (Icc a t) x := by
    rw [(bndThmp_vertex_radius_hasDeriv Λ t x).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hat x hx)]
    have h := mul_nonpos_of_nonpos_of_nonneg hΛ.le (sq_nonneg (x - t))
    linarith
  obtain ⟨hf₀,hf₁,hf₂,hf₃,hf₄⟩ := bndThmp_vertex_radius_jets (Λ := Λ) hat
  have match_jets {F : ℝ → ℝ} {z : ℝ}
      (hj : F t = 0 ∧ iteratedDerivWithin 1 F (Icc t z) t = 1 / 2 ∧
        iteratedDerivWithin 2 F (Icc t z) t = 0 ∧
        iteratedDerivWithin 3 F (Icc t z) t = -Λ / 4 ∧
        iteratedDerivWithin 4 F (Icc t z) t = 0)
      (j : ℕ) (hle : j ≤ 4) :
      iteratedDerivWithin j f (Icc a t) t = iteratedDerivWithin j F (Icc t z) t := by
    obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hj
    interval_cases j
    · simpa using hf₀.trans h₀.symm
    · exact hf₁.trans h₁.symm
    · exact hf₂.trans h₂.symm
    · exact hf₃.trans h₃.symm
    · exact hf₄.trans h₄.symm
  obtain ⟨hPl,hPr,hP⟩ := bndThmp_splice_increasing hat htb hf hr hfp hrp (match_jets hrj)
  obtain ⟨hQl,hQr,hQ⟩ := bndThmp_splice_increasing hat htB hf hR hfp hRp (match_jets hRj)
  change EqOn P f (Icc a t) at hPl
  change EqOn P r (Icc t b) at hPr
  change EqOn Q f (Icc a t) at hQl
  change EqOn Q R (Icc t B) at hQr
  change IsIncrDiffeoOn 4 P P' (Icc a b) (Icc (f a) (r b)) at hP
  have hQ' : IsIncrDiffeoOn 4 Q Q' (Icc a B) (Icc (f a) (r b)) := by
    rw [hmatch]
    exact hQ
  obtain ⟨hH,_⟩ := bn11_composed_gauge hQ'.symm hP.symm
  have hH : IsIncrDiffeoOn 4 (Q' ∘ P) (P' ∘ Q) (Icc a b) (Icc a B) := hH
  have hfix (x : ℝ) (hx : x ∈ Icc a t) : (Q' ∘ P) x = x := by
    change Q' (P x) = x
    rw [hPl hx, ← hQl hx]
    exact hQ'.leftInvOn ⟨hx.1,hx.2.trans htB.le⟩
  have htop (x : ℝ) (hx : x ∈ Icc t b) : (Q' ∘ P) x ∈ Icc t B := by
    have hx' : x ∈ Icc a b := ⟨hat.le.trans hx.1,hx.2⟩
    have ht' : t ∈ Icc a b := ⟨hat.le,htb.le⟩
    refine ⟨?_,(hH.mapsTo hx').2⟩
    simpa only [hfix t ⟨hat.le,le_rfl⟩] using hH.strictMonoOn.monotoneOn ht' hx' hx.1
  refine ⟨Q' ∘ P,P' ∘ Q,hH,hfix,htop,?_⟩
  intro x hx
  refine (hQr (htop x hx)).symm.trans ?_
  change Q (Q' (P x)) = r x
  exact (hQ'.rightInvOn (hP.mapsTo ⟨hat.le.trans hx.1,hx.2⟩)).trans (hPr hx)

end CriticalCollapse.Cond
