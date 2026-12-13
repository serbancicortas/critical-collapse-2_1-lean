module

public import CriticalCollapse.Proofs.CondBND_THMp.BulkOverlap
public import CriticalCollapse.Proofs.CondBND_THMp.RadiusJets
public import CriticalCollapse.Proofs.BnChainE.JetErrorBridge

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology Function Bnc181 BnChainD BnChainE

set_option autoImplicit false

/-- Near-centre and tangential top convergence control the initial-cone
jets on the overlap, including its right endpoint. -/
theorem bndThmp_cone_overlap_of_boundaries
    {Λ a c H σ w : ℝ} {s Hn : ℕ → ℝ}
    {Ω r φ : ℕ → ℝ × ℝ → ℝ} {Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ}
    (hac : a < c) (hσ : 0 < σ) (hw : 0 < w) (hH : c + w / 2 < H)
    (hs : Tendsto s atTop (𝓝 0)) (hHn : ∀ n, c + w / 2 < Hn n)
    (ha' : ∀ n, a-s n < c)
    (hB₀ : IsDoubleNullSolution 3 Λ (bnc04Domain (a - σ) c H) Ω₀ r₀ φ₀)
    (hr₀ : ∀ p ∈ bnc04Domain (a - σ) c H, p ∉ centerLine → 0 < r₀ p)
    (hB : ∀ n, let Q := bnc04Domain (a - s n) c (Hn n)
      IsDoubleNullSolution 3 Λ Q (Ω n) (r n) (φ n) ∧
      ∀ p ∈ Q, p ∉ centerLine → 0 < r n p) :
    let Q := fun n => bnc04Domain (a-s n) c (Hn n)
    let Q₀ := bnc04Domain (a-σ) c H
    let F := fun n => bndField (Ω n) (r n) (φ n)
    let F₀ := bndField Ω₀ r₀ φ₀
    let I := fun n => Icc (a-s n) (Hn n)
    (∀ j : Fin 3, ∀ δ > 0, ∀ᶠ n in atTop, ∀ p ∈ Q n ∩ Q₀, p.2 ≤ p.1+w →
      ‖bnc05Jet (Q n) ((![r n,fun q => Real.log (Ω n q),φ n] : Fin 3 → ℝ × ℝ → ℝ) j) p -
        bnc05Jet Q₀ ((![r₀,fun q => Real.log (Ω₀ q),φ₀] : Fin 3 → ℝ × ℝ → ℝ) j) p‖ < δ) →
    (∀ δ > 0, ∀ᶠ n in atTop, ∀ v ∈ Icc c (min H (Hn n)),
      ‖bndL1PairEquiv (bndV (Q n) (F n) (c,v) - bndV Q₀ F₀ (c,v))‖ ≤ δ) →
    ∀ j ≤ 2, ∀ δ > 0, ∀ᶠ n in atTop, ∀ x ∈ Icc (a-s n) (min H (Hn n)),
      |iteratedDerivWithin j (fun v => r n (a-s n,v)) (I n) x -
        (partialV Q₀)^[j] r₀ (a-s n,x)| < δ ∧
      |iteratedDerivWithin j (fun v => φ n (a-s n,v)) (I n) x -
        (partialV Q₀)^[j] φ₀ (a-s n,x)| < δ := by
  intro Q Q₀ F F₀ I hnear htop j hj δ hδ
  have hFr (n : ℕ) : ContDiffOn ℝ 2 (F n) (Q n) :=
    (bndBulk_field_regular (hB n).1).of_le (by norm_num)
  have hFr₀ : ContDiffOn ℝ 2 F₀ Q₀ := (bndBulk_field_regular hB₀).of_le (by norm_num)
  have hbulk := bndThmp_bulk_on_overlap hac hσ hw hH hs
    (Eventually.of_forall hHn) hB₀ hr₀ (Eventually.of_forall hB)
    (by
      intro β hβ
      filter_upwards [hnear 0 (β/15) (by positivity),hnear 1 (β/15) (by positivity),
        hnear 2 (β/15) (by positivity), hs.eventually (eventually_lt_nhds hσ)]
        with n h₀ h₁ h₂ hsn p hp hseam
      have hpQ : p ∈ Q n := ⟨hp.1,hp.2.1,by linarith [hp.2.2.1],
        hp.2.2.2.trans (min_le_right _ _)⟩
      have hpQ₀ : p ∈ Q₀ := ⟨by linarith [hp.1],hp.2.1,hpQ.2.2.1,
        hp.2.2.2.trans (min_le_left _ _)⟩
      have hwidth : p.2 ≤ p.1+w := by linarith
      have hb := bndBulk_error_of_scalar_jets (hB n).1.2.1 hB₀.2.1 (hFr n) hFr₀ hpQ hpQ₀
        (h₀ p ⟨hpQ,hpQ₀⟩ hwidth).le (h₁ p ⟨hpQ,hpQ₀⟩ hwidth).le (h₂ p ⟨hpQ,hpQ₀⟩ hwidth).le
      linarith only [hb])
    (by
      intro β hβ
      filter_upwards [htop β hβ] with n hn p hp hc'
      have hv : p.2 ∈ Icc c (min H (Hn n)) := ⟨by linarith [hp.2.2.1],hp.2.2.2⟩
      have he : (c,p.2) = p := Prod.ext hc'.symm rfl
      simpa only [he] using hn p.2 hv)
  let ℓr : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let ℓφ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let k : Fin 7 := if j = 0 then 0 else if j = 1 then 2 else 6
  have hk {D : Set (ℝ × ℝ)} (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
      bnc05Jet D g p k = (partialV D)^[j] g p := by
    dsimp only [k]
    interval_cases j <;> rfl
  filter_upwards [hbulk δ hδ,hnear 0 δ hδ,hnear 2 δ hδ,
    hs.eventually (eventually_lt_nhds hσ)] with n hbulk' hnr hnf hsn x hx
  let p : ℝ × ℝ := (a-s n,x)
  have hmap (v : ℝ) (hv : v ∈ I n) : (a-s n,v) ∈ Q n := ⟨le_rfl,(ha' n).le,hv.1,hv.2⟩
  have hxI : x ∈ I n := ⟨hx.1,hx.2.trans (min_le_right _ _)⟩
  have hp := hmap x hxI
  have hp₀ : p ∈ Q₀ := ⟨by dsimp [p]; linarith,(ha' n).le,hx.1,hx.2.trans (min_le_left _ _)⟩
  have hR : ContDiffOn ℝ j (r n) (Q n) := ((hB n).1.2.2.2.1).of_le (by
    exact_mod_cast hj.trans (show 2 ≤ 4 by decide))
  have hP : ContDiffOn ℝ j (φ n) (Q n) := ((hB n).1.2.2.2.2.1).of_le (by
    exact_mod_cast hj.trans (show 2 ≤ 3 by decide))
  rw [bndThmp_outgoing_trace_jet ((ha' n).trans (by linarith [hHn n])) (hB n).1.2.1 hmap j hR hxI,
    bndThmp_outgoing_trace_jet ((ha' n).trans (by linarith [hHn n])) (hB n).1.2.1 hmap j hP hxI]
  by_cases hclose : x ≤ a-s n+w
  · have hr' := (norm_le_pi_norm _ k).trans_lt (hnr p ⟨hp,hp₀⟩ hclose)
    have hf' := (norm_le_pi_norm _ k).trans_lt (hnf p ⟨hp,hp₀⟩ hclose)
    change ‖(bnc05Jet (Q n) (r n) p - bnc05Jet Q₀ r₀ p) k‖ < δ at hr'
    change ‖(bnc05Jet (Q n) (φ n) p - bnc05Jet Q₀ φ₀ p) k‖ < δ at hf'
    simpa only [Pi.sub_apply,Real.norm_eq_abs,hk] using And.intro hr' hf'
  · have hP' : p ∈ bndBulkDomain (a-s n) c (min H (Hn n)) w :=
      ⟨le_rfl,(ha' n).le,by dsimp [p]; linarith [le_of_not_ge hclose],hx.2⟩
    let W := bndJet (Q n) (F n) p
    let W₀ := bndJet Q₀ F₀ p
    have hE : ‖W-W₀‖ < δ := (bndBulk_error_dominates W W₀).1.trans_lt (hbulk' p hP')
    let comps := fun (W : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) =>
      (![W.1,W.2.2.1,W.2.2.2.2] : Fin 3 → ℝ × ℝ × ℝ)
    have comp (i : Fin 3) : ‖comps W i - comps W₀ i‖ ≤ ‖W-W₀‖ := by
      fin_cases i
      · change ‖(W-W₀).1‖ ≤ _
        exact norm_fst_le _
      · change ‖(W-W₀).2.2.1‖ ≤ _
        exact (norm_fst_le _).trans ((norm_snd_le _).trans (norm_snd_le _))
      · change ‖(W-W₀).2.2.2.2‖ ≤ _
        exact (norm_snd_le _).trans ((norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le _)))
    let i : Fin 3 := ⟨j,by omega⟩
    have he (ℓ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) :
        |(partialV (Q n))^[j] (fun q => ℓ (F n q)) p -
          (partialV Q₀)^[j] (fun q => ℓ (F₀ q)) p| =
          |ℓ (comps W i)-ℓ (comps W₀ i)| := by
      have hn := bndBulk_scalar_jet (hB n).1.2.1 (hFr n) ℓ hp
      have h0 := bndBulk_scalar_jet hB₀.2.1 hFr₀ ℓ hp₀
      rw [← hk,← hk]
      dsimp only [i,k]
      interval_cases j
      · exact congrArg₂ (fun x y : ℝ => |x-y|) (congrFun hn 0).symm (congrFun h0 0).symm
      · exact congrArg₂ (fun x y : ℝ => |x-y|) (congrFun hn 2).symm (congrFun h0 2).symm
      · exact congrArg₂ (fun x y : ℝ => |x-y|) (congrFun hn 4).symm (congrFun h0 4).symm
    refine ⟨?_,?_⟩
    · change |(partialV (Q n))^[j] (fun q => ℓr (F n q)) p -
        (partialV Q₀)^[j] (fun q => ℓr (F₀ q)) p| < δ
      rw [he]
      exact ((norm_fst_le (comps W i-comps W₀ i)).trans (comp i)).trans_lt hE
    · change |(partialV (Q n))^[j] (fun q => ℓφ (F n q)) p -
        (partialV Q₀)^[j] (fun q => ℓφ (F₀ q)) p| < δ
      rw [he]
      exact (((norm_snd_le (comps W i-comps W₀ i).2).trans (norm_snd_le _)).trans (comp i)).trans_lt hE

end CriticalCollapse.Cond
