module

public import CriticalCollapse.Proofs.B0x287.ClassA

@[expose] public section

namespace CriticalCollapse.B0x287

open Set B0 DoubleNull
open scoped ContDiff

/-- Graph node B0-CLASS-a#a2-gauge-change,
concrete image-domain intermediate: construct the actual radius gauge from the
paper radius, its smooth inverse, all transported fields, and the smooth initial
scalar on every compact radial interval in the image. Identifying this image with
[0,v_star) and D_0^< is the remaining endpoint/domain bridge. -/
theorem b0ClassA2_onImage {uIn : ℝ} {Ωp rp φp : ℝ × ℝ → ℝ} (huIn : uIn < 0)
    (hB0CLASSa1 : ContDiffOn ℝ ∞ Ωp (b0D uIn) ∧
      ContDiffOn ℝ ∞ rp (b0D uIn) ∧ ContDiffOn ℝ ∞ φp (b0D uIn))
    (hfd : ∀ u ∈ Ico uIn 0,
      1 ≤ derivWithin (fun s => 2 * rp (uIn,s)) (Ico uIn 0) u)
    (hf0 : 2 * rp (uIn,uIn) = 0) :
    let I := Ico uIn 0
    let f := fun s => 2 * rp (uIn,s)
    let fi := Function.invFunOn f I
    let J := f '' I
    let D := (fun q : ℝ × ℝ => (f q.1, f q.2)) '' b0D uIn
    let rm := fun p : ℝ × ℝ => rp (fi p.1, fi p.2)
    let φm := fun p : ℝ × ℝ => φp (fi p.1, fi p.2)
    let Ωm := fun p : ℝ × ℝ => Ωp (fi p.1, fi p.2) /
      (derivWithin f I (fi p.1) * derivWithin f I (fi p.2))
    (∀ k : ℕ, 1 ≤ k → IsIncrDiffeoOn k f fi I J) ∧
    ContDiffOn ℝ ∞ Ωm D ∧ ContDiffOn ℝ ∞ rm D ∧ ContDiffOn ℝ ∞ φm D ∧
    ∀ ρ1 : ℝ, 0 ≤ ρ1 → 2 * ρ1 ∈ J →
      ContDiffOn ℝ ∞ (fun ρ => φm (0,2 * ρ)) (Icc 0 ρ1) := by
  intro I f fi J D rm φm Ωm
  have hmaps : MapsTo (fun s : ℝ => (uIn,s)) I (b0D uIn) :=
    fun s hs => ⟨le_rfl, hs.1, hs.2⟩
  have hf : ContDiffOn ℝ ∞ f I :=
    contDiffOn_const.mul (hB0CLASSa1.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hmaps)
  have hnt : I.Nontrivial :=
    ⟨uIn, ⟨le_rfl, huIn⟩, uIn / 2, ⟨by linarith, by linarith⟩, by linarith⟩
  have hF : ∀ k : ℕ, 1 ≤ k → IsIncrDiffeoOn k f fi I J := by
    intro k hk
    exact Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Ico hnt
      (hf.of_le (by simp)) hk (fun u hu => lt_of_lt_of_le zero_lt_one (hfd u hu))
  have hsub : b0D uIn ⊆ I ×ˢ I := fun p hp =>
    ⟨⟨hp.1,hp.2.1.trans_lt hp.2.2⟩, ⟨hp.1.trans hp.2.1,hp.2.2⟩⟩
  have hR : ∀ k : ℕ, IsNullReparam (k + 1) f fi f fi I J I J (b0D uIn) D :=
    fun k => ⟨hF (k + 1) (by omega), hF (k + 1) (by omega), hsub, rfl⟩
  have hr : ∀ q ∈ b0D uIn, rm (f q.1,f q.2) = rp q := by
    intro q hq
    dsimp only [rm]
    rw [(hF 1 le_rfl).leftInvOn (hsub hq).1, (hF 1 le_rfl).leftInvOn (hsub hq).2]
  have hφ : ∀ q ∈ b0D uIn, φm (f q.1,f q.2) = φp q := by
    intro q hq
    dsimp only [φm]
    rw [(hF 1 le_rfl).leftInvOn (hsub hq).1, (hF 1 le_rfl).leftInvOn (hsub hq).2]
  have hΩ : ∀ q ∈ b0D uIn, Ωm (f q.1,f q.2) =
      Ωp q / (derivWithin f I q.1 * derivWithin f I q.2) := by
    intro q hq
    dsimp only [Ωm]
    rw [(hF 1 le_rfl).leftInvOn (hsub hq).1, (hF 1 le_rfl).leftInvOn (hsub hq).2]
  obtain ⟨hΩm, hrm, hφm⟩ := b0ClassA2_smoothTransport hR hr hφ hΩ hB0CLASSa1
  refine ⟨hF, hΩm, hrm, hφm, ?_⟩
  intro ρ1 hρ1 hρJ
  have h0J : (0 : ℝ) ∈ J := by
    rw [← hf0]
    exact mem_image_of_mem f (show uIn ∈ I from ⟨le_rfl,huIn⟩)
  have hsegment : Icc 0 (2 * ρ1) ⊆ J := (hF 1 le_rfl).ordConnected'.out h0J hρJ
  apply hφm.comp (contDiffOn_const.prodMk (contDiffOn_const.mul contDiffOn_id))
  intro ρ hρ
  have hvJ : 2 * ρ ∈ J := hsegment ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have hfi := (hF 1 le_rfl).mapsTo_inv hvJ
  refine ⟨(uIn,fi (2 * ρ)), ⟨le_rfl,hfi.1,hfi.2⟩, ?_⟩
  apply Prod.ext
  · exact hf0
  · exact (hF 1 le_rfl).rightInvOn hvJ

/-- Graph node B0-CLASS-a#a2-gauge-change:
an increasing interval diffeomorphism maps the entire paper triangle, including
its closed centre and initial edges, onto the exact past-of-centre model region. -/
theorem classA2_modelPastImage {uIn vStar : ℝ} {f fi : ℝ → ℝ} {k : ℕ}
    (h : IsIncrDiffeoOn k f fi (Ico uIn 0) (Ico 0 vStar)) :
    (fun q : ℝ × ℝ => (f q.1,f q.2)) '' b0D uIn = modelPast vStar := by
  apply Subset.antisymm
  · rintro _ ⟨q,hq,rfl⟩
    have hu : q.1 ∈ Ico uIn 0 := ⟨hq.1,hq.2.1.trans_lt hq.2.2⟩
    have hv : q.2 ∈ Ico uIn 0 := ⟨hq.1.trans hq.2.1,hq.2.2⟩
    exact ⟨(h.mapsTo hu).1,h.strictMonoOn.monotoneOn hu hv hq.2.1,(h.mapsTo hv).2⟩
  · intro p hp
    have hu : p.1 ∈ Ico 0 vStar := ⟨hp.1,hp.2.1.trans_lt hp.2.2⟩
    have hv : p.2 ∈ Ico 0 vStar := ⟨hp.1.trans hp.2.1,hp.2.2⟩
    have hui := h.mapsTo_inv hu
    have hvi := h.mapsTo_inv hv
    refine ⟨(fi p.1,fi p.2), ⟨hui.1,h.symm.strictMonoOn.monotoneOn hu hv hp.2.1,hvi.2⟩, ?_⟩
    exact Prod.ext (h.rightInvOn hu) (h.rightInvOn hv)

/-- Graph node B0-CLASS-a#a2-gauge-change,
endpoint form: the concrete radius gauge, exact model-domain image, smooth fields,
and every compact initial-data interval are obtained once the source endpoint
identification f(u)->v_star and centre normalization are supplied. -/
theorem b0ClassA2_fromEndpoint {uIn vStar : ℝ} {Ωp rp φp : ℝ × ℝ → ℝ} (huIn : uIn < 0)
    (hB0CLASSa1 : ContDiffOn ℝ ∞ Ωp (b0D uIn) ∧
      ContDiffOn ℝ ∞ rp (b0D uIn) ∧ ContDiffOn ℝ ∞ φp (b0D uIn))
    (hfd : ∀ u ∈ Ico uIn 0,
      1 ≤ derivWithin (fun s => 2 * rp (uIn,s)) (Ico uIn 0) u)
    (hf0 : 2 * rp (uIn,uIn) = 0)
    (hlim : Filter.Tendsto (fun s => 2 * rp (uIn,s)) (nhdsWithin 0 (Iio 0)) (nhds vStar)) :
    let I := Ico uIn 0
    let f := fun s => 2 * rp (uIn,s)
    let fi := Function.invFunOn f I
    let rm := fun p : ℝ × ℝ => rp (fi p.1,fi p.2)
    let φm := fun p : ℝ × ℝ => φp (fi p.1,fi p.2)
    let Ωm := fun p : ℝ × ℝ => Ωp (fi p.1,fi p.2) /
      (derivWithin f I (fi p.1) * derivWithin f I (fi p.2))
    (∀ k : ℕ, 1 ≤ k → IsIncrDiffeoOn k f fi I (Ico 0 vStar)) ∧
    (fun q : ℝ × ℝ => (f q.1,f q.2)) '' b0D uIn = modelPast vStar ∧
    ContDiffOn ℝ ∞ Ωm (modelPast vStar) ∧ ContDiffOn ℝ ∞ rm (modelPast vStar) ∧
    ContDiffOn ℝ ∞ φm (modelPast vStar) ∧
    ∀ ρ1 : ℝ, 0 ≤ ρ1 → ρ1 < vStar / 2 →
      ContDiffOn ℝ ∞ (fun ρ => φm (0,2 * ρ)) (Icc 0 ρ1) := by
  intro I f fi rm φm Ωm
  obtain ⟨hF,hΩm,hrm,hφm,hdata⟩ := b0ClassA2_onImage huIn hB0CLASSa1 hfd hf0
  have hJ : f '' I = Ico 0 vStar :=
    gauge_halfOpen_image huIn (hF 1 le_rfl).contDiffOn.continuousOn
      (hF 1 le_rfl).strictMonoOn hf0 hlim
  have hF' : ∀ k : ℕ, 1 ≤ k → IsIncrDiffeoOn k f fi I (Ico 0 vStar) := by
    intro k hk
    have hh : IsIncrDiffeoOn k f fi I (f '' I) := hF k hk
    rw [hJ] at hh
    exact hh
  have hD := classA2_modelPastImage (hF' 1 le_rfl)
  rw [hD] at hΩm hrm hφm
  refine ⟨hF',hD,hΩm,hrm,hφm,?_⟩
  intro ρ1 hρ1 hρstar
  apply hdata ρ1 hρ1
  rw [hJ]
  exact ⟨by linarith,by linarith⟩

end CriticalCollapse.B0x287
