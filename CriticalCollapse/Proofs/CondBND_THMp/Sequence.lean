module

public import CriticalCollapse.Proofs.CondBND_THMp.CornerOverlap
public import CriticalCollapse.Proofs.CondBND_THMp.Radial
public import CriticalCollapse.Proofs.CondBND_THMp.ConeOverlap
public import CriticalCollapse.Proofs.CondBND_THMp.LowerStrip
public import CriticalCollapse.Proofs.CondBND_THMp.TopOverlap
public import CriticalCollapse.Proofs.CondBND_THMp.MovingInitialCone
public import CriticalCollapse.Proofs.BnChainE.BulkTopTrace
public import CriticalCollapse.Proofs.BnChainE.ConeProjection
public import CriticalCollapse.Proofs.BnChainE.SolutionExtension
public import CriticalCollapse.Proofs.Tr215.RadiusPositivity

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology Function BnChainB BnChainE BnChainD Bnc181 Bnc04b DoubleNull Elem
open scoped Pointwise

set_option autoImplicit false

private theorem bndThmp_positive_off_centre {Λ a t X : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (bnc04Domain a t X) Ω r φ)
    (hp : ∀ p ∈ bnc04Domain a t X, 0 < partialV (bnc04Domain a t X) r p)
    (hz : ∀ u ∈ Icc a t, r (u,u) = 0) :
    ∀ p ∈ bnc04Domain a t X, p ∉ centerLine → 0 < r p := by
  intro p hm ho
  have hl : p.1 < p.2 := lt_of_le_of_ne hm.2.2.1 ho
  have hX : p.1 < X := hl.trans_le hm.2.2.2
  have hd (v : ℝ) (hv : v ∈ Icc p.1 X) : (p.1,v) ∈ bnc04Domain a t X :=
    ⟨hm.1,hm.2.1,hv.1,hv.2⟩
  have hreg := hs.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hd
  have hmono : StrictMonoOn (fun v => r (p.1,v)) (Icc p.1 X) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hreg.continuousOn
    · intro x hx
      exact (GammaCe.trace_hasDerivWithinAt hd (hs.2.2.2.1.differentiableOn
        (by norm_num) _ (hd x (interior_subset hx)))).mono interior_subset
    · intro x hx
      exact hp _ (hd x (interior_subset hx))
  have hh := hmono ⟨le_rfl,hX.le⟩ hm.2.2 hl
  change r (p.1,p.1) < r p at hh
  rw [hz _ ⟨hm.1,hm.2.1⟩] at hh
  exact hh

/-- Stability for the members in a single background chart. The top
endpoints only need a common lower bound above the moving vertices. -/
theorem bndThmp_common_chart_sequence
    {Λ a U B εa εb ε₀ ρ q : ℝ} {εn : ℕ → ℝ}
    {Dbg : Set (ℝ × ℝ)} {Ωb rb φb : ℝ × ℝ → ℝ}
    {Y : ℝ → ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hρ : 0 < ρ) (ha : 0 < εa) (hab : εa < εb)
    (he₀ : ε₀ ∈ Icc εa εb) (hen : ∀ n, εn n ∈ Icc εa εb)
    (hlim : Tendsto εn atTop (𝓝 ε₀))
    (haT : a < uEps εb) (hU : uEps εa < U)
    (hbackground : IsDoubleNullSolution 3 Λ Dbg Ωb rb φb)
    (hslope : ∀ p ∈ Dbg, 0 < partialV Dbg rb p)
    (hgeom : ∀ ε ∈ Icc εa εb, Y ε ∈ Icc U B ∧
      bnc04Domain a (uEps ε) B ⊆ Dbg)
    (hmember : ∀ ε ∈ Icc εa εb,
      let t := uEps ε
      let D := bnc04Domain a t (Y ε)
      IsDoubleNullSolution 3 Λ D (Ω ε) (r ε) (φ ε) ∧
      (∀ p ∈ D, 0 < partialV D (r ε) p) ∧
      (∀ u ∈ Icc a t, r ε (u,u) = 0 ∧ Ω ε (u,u) = 1 ∧
        partialV D (r ε) (u,u) = 1 / 2 ∧ φ ε (u,u) = (1-ε)*phiCenterLog q u) ∧
      (∀ v ∈ Icc t (Y ε), let d := bndTopData Dbg Ωb rb φb ε v
        r ε (t,v) = d.1 ∧ Ω ε (t,v) = Real.exp d.2.1 ∧ φ ε (t,v) = d.2.2) ∧
      ρ < r ε (a,Y ε)) :
    Tendsto (fun n => YClass.ckNorm 2 ρ
      (coneDatum a a (Y (εn n)) (r (εn n)) (φ (εn n)) -
        coneDatum a a (Y ε₀) (r ε₀) (φ ε₀))) atTop (𝓝 0) := by
  let t := uEps ε₀
  let H := Y ε₀
  let s := fun n => uEps (εn n)-t
  let Hn := fun n => Y (εn n)-s n
  let E := fun ε => bnc04Domain a (uEps ε) (Y ε)
  let psh := fun n (p : ℝ × ℝ) => (p.1+s n,p.2+s n)
  let Ωn := fun n => Ω (εn n) ∘ psh n
  let rn := fun n => r (εn n) ∘ psh n
  let φn := fun n => φ (εn n) ∘ psh n
  let Q := fun n => bnc04Domain (a-s n) t (Hn n)
  have hepos {ε : ℝ} (he : ε ∈ Icc εa εb) : 0 < ε := ha.trans_le he.1
  have htimes (ε : ℝ) (he : ε ∈ Icc εa εb) : uEps ε ∈ Icc (uEps εb) (uEps εa) :=
    ⟨bn01_strictAntiOn.antitoneOn (hepos he) (ha.trans hab) he.2,
      bn01_strictAntiOn.antitoneOn ha (hepos he) he.1⟩
  have hal (ε : ℝ) (he : ε ∈ Icc εa εb) : a < uEps ε := haT.trans_le (htimes ε he).1
  have htop (ε : ℝ) (he : ε ∈ Icc εa εb) : uEps ε < Y ε :=
    ((htimes ε he).2.trans_lt hU).trans_le (hgeom ε he).1.1
  have ht : t < 0 := uEps_neg (hepos he₀)
  have hat : a < t := hal _ he₀
  have htH : t < H := htop _ he₀
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa only [s,t,sub_self,Function.comp_def] using
      (((bn01_continuousOn.continuousAt (isOpen_Ioi.mem_nhds (hepos he₀))).tendsto.comp hlim).sub_const t)
  have hpos (ε : ℝ) (he : ε ∈ Icc εa εb) : ∀ p ∈ E ε, p ∉ centerLine → 0 < r ε p :=
    bndThmp_positive_off_centre (hmember _ he).1 (hmember _ he).2.1
      (fun u hu => ((hmember _ he).2.2.1 u hu).1)
  let datum := fun u => (1-ε₀)*phiCenterLog q u
  have hdatum : ContDiffOn ℝ 4 datum (Icc (a-1) t) :=
    contDiffOn_const.mul (contDiffOn_const.mul
      (contDiffOn_id.neg.log (fun u hu => (neg_pos.mpr (hu.2.trans_lt ht)).ne')))
  obtain ⟨σ,hσ,_,Ω₀,r₀,φ₀,hsol₀,hagree,hcen₀,hpos₀,htrace₀⟩ :=
    bndExt_from_solution hΛ hat htH hdatum (hmember _ he₀).1
      (fun ⟨u,v⟩ ⟨hp,he⟩ => by
        change u = v at he
        subst v
        obtain ⟨hr,hΩ,hp',hφ⟩ := (hmember _ he₀).2.2.1 u ⟨hp.1,hp.2.1⟩
        exact ⟨hr,hp',hΩ,hφ⟩) (hmember _ he₀).2.1
  let Q₀ := bnc04Domain (a-σ) t H
  have hcen₀' (u : ℝ) (hu : (u,u) ∈ Q₀) := hcen₀ (u,u) ⟨hu,rfl⟩
  have sh (n : ℕ) :
      IsDoubleNullSolution 3 Λ (Q n) (Ωn n) (rn n) (φn n) ∧
      (∀ p ∈ Q n, p ∉ centerLine → 0 < rn n p) ∧
      (∀ u, (u,u) ∈ Q n → rn n (u,u) = 0 ∧ partialV (Q n) (rn n) (u,u) = 1 / 2 ∧
        Ωn n (u,u) = 1 ∧ φn n (u,u) = (1-εn n)*phiCenterLog q (u+s n)) := by
    have hh := bndShift_normalized (s := s n) (hmember _ (hen n)).1 (hpos _ (hen n))
      (fun u hu => by
        obtain ⟨hr,hΩ,hv,hφ⟩ := (hmember _ (hen n)).2.2.1 u ⟨hu.1,hu.2.1⟩
        exact ⟨hr,hv,hΩ,hφ⟩)
    simpa only [s,t,Hn,sub_sub_cancel,Q,Ωn,rn,φn,psh,comp_def] using hh
  obtain ⟨w₀,hw₀,hlower⟩ := bndThmp_translated_lower_strip (q := q) hΛ hσ (hepos he₀)
    hlim hat htH (fun n => htop _ (hen n))
    (fun n => ⟨(hmember _ (hen n)).1,hpos _ (hen n),fun u hu => by
      obtain ⟨hr,hΩ,hv,hφ⟩ := (hmember _ (hen n)).2.2.1 u ⟨hu.1,hu.2.1⟩
      exact ⟨hr,hv,hΩ,hφ⟩⟩) ⟨hsol₀,hpos₀,hcen₀'⟩
  let w := min w₀ (min ((uEps εb-a)/2) ((U-uEps εa)/2))
  have hw : 0 < w := lt_min hw₀ (lt_min (by linarith) (by linarith))
  have hww : w ≤ w₀ := min_le_left _ _
  have hwa : w ≤ (uEps εb-a)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hwU : w ≤ (U-uEps εa)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hl (n : ℕ) : a-s n < t-w := by
    dsimp [s]; linarith [ (htimes _ (hen n)).1]
  have hh (n : ℕ) : t+w < Hn n := by
    dsimp [Hn,s]; linarith [(htimes _ (hen n)).2,(hgeom _ (hen n)).1.1]
  have hl₀ : a-σ < t-w := by linarith [(htimes _ he₀).1]
  have hh₀ : t+w < H := by dsimp [H]; linarith [(htimes _ he₀).2,(hgeom _ he₀).1.1]
  have hfit (n : ℕ) : bncQuadrant t w ⊆ Q n :=
    fun _ hp => ⟨(hl n).le.trans hp.1.1,hp.1.2,hp.1.2.trans hp.2.1,hp.2.2.trans (hh n).le⟩
  have hfit₀ : bncQuadrant t w ⊆ Q₀ :=
    fun _ hp => ⟨hl₀.le.trans hp.1.1,hp.1.2,hp.1.2.trans hp.2.1,hp.2.2.trans hh₀.le⟩
  let F := fun n => bndField (Ωn n) (rn n) (φn n)
  let F₀ := bndField Ω₀ r₀ φ₀
  let data := bndTopData Dbg Ωb rb φb
  let In := fun n => Icc t (Hn n)
  let I₀ := Icc t H
  have hdata := bndThmp_top_jets_on_overlap (X := Y) ha hab he₀ hen hlim hbackground hslope
    (fun ε he => ⟨htop _ he,(hgeom _ he).1.2⟩)
    (fun ε he v hv => (hgeom _ he).2 ⟨(hal _ he).le,le_rfl,hv.1,hv.2⟩)
  have hFt (n : ℕ) : EqOn (fun v => F n (t,v)) (fun v => data (εn n) (v+s n)) (In n) := by
    intro v hv
    have hmem : v+s n ∈ Icc (uEps (εn n)) (Y (εn n)) := by
      change t ≤ v ∧ v ≤ Y (εn n)-s n at hv
      exact ⟨by dsimp [s]; linarith [hv.1],by linarith [hv.2]⟩
    obtain ⟨hr,hΩ,hφ⟩ := (hmember _ (hen n)).2.2.2.1 _ hmem
    have e : t+s n = uEps (εn n) := by dsimp [s]; ring
    have hr' : rn n (t,v) = (data (εn n) (v+s n)).1 := by simpa [rn,psh,e,data] using hr
    have hΩ' : Ωn n (t,v) = Real.exp (data (εn n) (v+s n)).2.1 := by
      simpa [Ωn,psh,e,data] using hΩ
    have hφ' : φn n (t,v) = (data (εn n) (v+s n)).2.2 := by simpa [φn,psh,e,data] using hφ
    exact Prod.ext hr' (Prod.ext ((congrArg Real.log hΩ').trans (Real.log_exp _)) hφ')
  have hF₀t : EqOn (fun v => F₀ (t,v)) (data ε₀) I₀ := by
    intro v hv
    obtain ⟨hΩ,hr,hφ⟩ := htrace₀ v hv
    obtain ⟨hr',hΩ',hφ'⟩ := (hmember _ he₀).2.2.2.1 v hv
    exact Prod.ext (hr.trans hr') (Prod.ext ((congrArg Real.log (hΩ.trans hΩ')).trans (Real.log_exp _))
      (hφ.trans hφ'))
  have htoplim (j : ℕ) (hj : j ≤ 2) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in atTop, ∀ v ∈ Icc t (min H (Hn n)),
        dist (iteratedDerivWithin j (fun v => F₀ (t,v)) I₀ v)
          (iteratedDerivWithin j (fun v => F n (t,v)) (In n) v) < δ := by
    filter_upwards [hdata j hj δ hδ] with n hn v hv
    have hv₀ : v ∈ I₀ := ⟨hv.1,hv.2.trans (min_le_left _ _)⟩
    have hvn : v ∈ In n := ⟨hv.1,hv.2.trans (min_le_right _ _)⟩
    have hS : s n +ᵥ In n = Icc (uEps (εn n)) (Y (εn n)) := by
      rw [vadd_Icc]
      change Icc (s n+t) (s n+(Y (εn n)-s n)) = _
      simp [s]
    rw [iteratedDerivWithin_congr hF₀t hv₀,iteratedDerivWithin_congr (hFt n) hvn,
      iteratedDerivWithin_comp_add_const,hS]
    exact hn v hv
  -- The same top comparison on the common fixed corner interval.
  have htopw (j : ℕ) (hj : j ≤ 2) :
      TendstoUniformlyOn (fun n => iteratedDerivWithin j (fun v => F n (t,v)) (Icc t (t+w)))
        (iteratedDerivWithin j (fun v => F₀ (t,v)) (Icc t (t+w))) atTop (Icc t (t+w)) := by
    have rr (n : ℕ) : ContDiffOn ℝ 2 (fun v => F n (t,v)) (In n) :=
      ((bndBulk_field_regular (sh n).1).of_le (by norm_num)).comp
        (contDiffOn_const.prodMk contDiffOn_id)
        (fun _ hv => ⟨(hl n).le.trans (by linarith),le_rfl,hv.1,hv.2⟩)
    have r₀ : ContDiffOn ℝ 2 (fun v => F₀ (t,v)) I₀ :=
      ((bndBulk_field_regular hsol₀).of_le (by norm_num)).comp
        (contDiffOn_const.prodMk contDiffOn_id)
        (fun _ hv => ⟨hl₀.le.trans (by linarith),le_rfl,hv.1,hv.2⟩)
    have hI := uniqueDiffOn_Icc (by linarith : t < t+w)
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [htoplim j hj δ hδ] with n hn v hv
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_subset (Icc_subset_Icc_right hh₀.le) hI (uniqueDiffOn_Icc htH)
      (r₀.of_le (by exact_mod_cast hj)) hv,
      iteratedFDerivWithin_subset (Icc_subset_Icc_right (hh n).le) hI
        (uniqueDiffOn_Icc (by linarith [hh n])) ((rr n).of_le (by exact_mod_cast hj)) hv]
    exact hn v ⟨hv.1,hv.2.trans (le_min hh₀.le (hh n).le)⟩
  let D' : Option ℕ → Set (ℝ × ℝ) := fun j => j.elim Q₀ Q
  let Ω' : Option ℕ → ℝ × ℝ → ℝ := fun j => j.elim Ω₀ Ωn
  let r' : Option ℕ → ℝ × ℝ → ℝ := fun j => j.elim r₀ rn
  let φ' : Option ℕ → ℝ × ℝ → ℝ := fun j => j.elim φ₀ φn
  let P := fun n => (![r' n,fun p => Real.log (Ω' n p),φ' n] : Fin 3 → ℝ × ℝ → ℝ)
  have hD' (j : Option ℕ) : bncQuadrant t w ⊆ D' j := j.rec hfit₀ hfit
  have hs' (j : Option ℕ) : IsDoubleNullSolution 3 Λ (D' j) (Ω' j) (r' j) (φ' j) :=
    j.rec hsol₀ (fun n => (sh n).1)
  have hcentre' (j : Option ℕ) : ∀ u, (u,u) ∈ D' j → r' j (u,u) = 0 ∧
      partialV (D' j) (r' j) (u,u) = 1/2 :=
    j.rec (fun u hu => ⟨(hcen₀' u hu).1,(hcen₀' u hu).2.1⟩)
      (fun n u hu => ⟨((sh n).2.2 u hu).1,((sh n).2.2 u hu).2.1⟩)
  have hdiag' {a' X' : ℝ} (h₁ : a' < t) (h₂ : t < X') :
      UniqueDiffWithinAt ℝ {u : ℝ | (u,u) ∈ bnc04Domain a' t X'} t := by
    have he : {u : ℝ | (u,u) ∈ bnc04Domain a' t X'} = Icc a' t := by
      ext u
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,le_rfl,h.2.trans h₂.le⟩⟩
    rw [he]
    exact uniqueDiffOn_Icc h₁ _ ⟨h₁.le,le_rfl⟩
  have hv (j : Option ℕ) : r' j (t,t) = 0 ∧ partialU (D' j) (r' j) (t,t) = -(1/2:ℝ) ∧
      partialV (D' j) (r' j) (t,t) = 1/2 := by
    have hp := hD' j (show (t,t) ∈ bncQuadrant t w from
      ⟨⟨by linarith,le_rfl⟩,le_rfl,by linarith⟩)
    have hdiag : UniqueDiffWithinAt ℝ {u : ℝ | (u,u) ∈ D' j} t :=
      j.rec (hdiag' (by linarith) htH)
        (fun n => hdiag' (by linarith [hl n]) (by linarith [hh n]))
    have hsum := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
      ((hs' j).2.2.2.1.differentiableOn (by norm_num) _ hp)
      (fun u hu => (hcentre' j u hu).1) hdiag ((hs' j).2.1 _ hp) hp
    exact ⟨(hcentre' j t hp).1,by linarith [hsum,(hcentre' j t hp).2],(hcentre' j t hp).2⟩
  have hnearL (j : Fin 3) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, a-s n ≤ p.1 → p.1 ≤ p.2 → p.2 ≤ t → p.2-p.1 ≤ w₀ →
        ‖bnc05Jet (Q n) (P (some n) j) p - bnc05Jet Q₀ (P none j) p‖ < δ := by
    filter_upwards [hlower δ hδ] with n hn p hp₁ hp₂ hp₃ hp₄
    have h := hn p hp₁ hp₂ hp₃ hp₄
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have htopwP (j : Fin 3) (k : ℕ) (hk : k ≤ 2) :
      TendstoUniformlyOn (fun n => iteratedDerivWithin k (fun v => P (some n) j (t,v)) (Icc t (t+w)))
        (iteratedDerivWithin k (fun v => P none j (t,v)) (Icc t (t+w))) atTop (Icc t (t+w)) := by
    let lfr : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    let lω : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let lφ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have hreg (n : ℕ) : ContDiffOn ℝ 2 (fun v => F n (t,v)) (Icc t (t+w)) :=
      ((bndBulk_field_regular (sh n).1).of_le (by norm_num)).comp
        (contDiffOn_const.prodMk contDiffOn_id)
        (fun _ hv => hfit n ⟨⟨by linarith,le_rfl⟩,hv⟩)
    have hreg₀ : ContDiffOn ℝ 2 (fun v => F₀ (t,v)) (Icc t (t+w)) :=
      ((bndBulk_field_regular hsol₀).of_le (by norm_num)).comp
        (contDiffOn_const.prodMk contDiffOn_id)
        (fun _ hv => hfit₀ ⟨⟨by linarith,le_rfl⟩,hv⟩)
    have hproj (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) :=
      bndThmp_projected_jet_limit L (by linarith : t < t+w) (Eventually.of_forall hreg) hreg₀ htopw k hk
    fin_cases j
    · exact hproj lfr
    · exact hproj lω
    · exact hproj lφ
  obtain ⟨η,hη,hcorner⟩ := bndThmp_upper_corner_of_edge_limits hΛ hw hD' hs' hv
    (fun j δ hδ => (hnearL j δ hδ).mono (fun n hn u hu => hn (u,t)
      ((hl n).le.trans hu.1) hu.2 le_rfl (by linarith [hu.1,hww]))) htopwP
  have hwhole (j : Fin 3) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in atTop, ∀ p ∈ Q n ∩ Q₀, p.2 ≤ p.1+η →
        ‖bnc05Jet (Q n) (P (some n) j) p - bnc05Jet Q₀ (P none j) p‖ < δ := by
    filter_upwards [hnearL j δ hδ,hcorner j δ hδ] with n hn hC p hp hgap
    by_cases h : p.2 ≤ t
    · exact hn p hp.1.1 hp.1.2.2.1 h (by linarith [hη.2,hww])
    · exact hC p ⟨⟨by linarith, hp.1.2.1⟩,by linarith,by linarith [hp.1.2.1]⟩
  have hVtop (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in atTop, ∀ v ∈ Icc t (min H (Hn n)),
        ‖bndL1PairEquiv (bndV (Q n) (F n) (t,v)-bndV Q₀ F₀ (t,v))‖ ≤ δ := by
    filter_upwards [htoplim 1 (by decide) (δ/12) (by positivity),
      htoplim 2 (by decide) (δ/12) (by positivity)] with n h₁ h₂ v hv
    have h₁' := h₁ v hv
    have h₂' := h₂ v hv
    have m₁ : MapsTo (fun v => (t,v)) (In n) (Q n) :=
      fun _ h => ⟨(hl n).le.trans (by linarith),le_rfl,h.1,h.2⟩
    have m₀ : MapsTo (fun v => (t,v)) I₀ Q₀ :=
      fun _ h => ⟨hl₀.le.trans (by linarith),le_rfl,h.1,h.2⟩
    obtain ⟨en₁,en₂⟩ := bndBulk_top_trace_jets (by linarith [hh n] : t < Hn n) (sh n).1.2.1
      ((bndBulk_field_regular (sh n).1).of_le (by norm_num)) m₁
      ⟨hv.1,hv.2.trans (min_le_right _ _)⟩
    obtain ⟨e₀₁,e₀₂⟩ := bndBulk_top_trace_jets htH hsol₀.2.1
      ((bndBulk_field_regular hsol₀).of_le (by norm_num)) m₀
      ⟨hv.1,hv.2.trans (min_le_left _ _)⟩
    rw [en₁,e₀₁,dist_comm,dist_eq_norm] at h₁'
    rw [en₂,e₀₂,dist_comm,dist_eq_norm] at h₂'
    let u := bndPartial (Q n) (0,1) (F n) (t,v) - bndPartial Q₀ (0,1) F₀ (t,v)
    let v' := bndPartial (Q n) (0,1) (bndPartial (Q n) (0,1) (F n)) (t,v) -
      bndPartial Q₀ (0,1) (bndPartial Q₀ (0,1) F₀) (t,v)
    have e₁ := (bndBulk_l1_field_comparison u).2
    have e₂ := (bndBulk_l1_field_comparison v').2
    change ‖bndL1PairEquiv (u,v')‖ ≤ δ
    rw [bndBulk_l1_pair]
    change ‖u‖ < δ/12 at h₁'
    change ‖v'‖ < δ/12 at h₂'
    linarith only [e₁,e₂,h₁',h₂',hδ]
  have hcones := bndThmp_cone_overlap_of_boundaries hat hσ hη.1
    (by linarith [hh₀,hη.2]) hs (fun n => by linarith [hh n,hη.2])
    (fun n => by linarith [hl n]) hsol₀ hpos₀ (fun n => ⟨(sh n).1,(sh n).2.1⟩) hwhole hVtop
  have oldsub : E ε₀ ⊆ Q₀ := fun _ hp => ⟨by linarith [hp.1],hp.2.1,hp.2.2⟩
  have init (x : ℝ) (hx : x ∈ Icc a H) : (a,x) ∈ E ε₀ :=
    ⟨le_rfl,hat.le,hx.1,hx.2⟩
  have hpr (x : ℝ) (hx : x ∈ Icc a H) : 0 < partialV Q₀ r₀ (a,x) := by
    rw [← Model2.partialV_subset oldsub (hmember _ he₀).1.2.1 (init x hx)
      (hsol₀.2.2.2.1.differentiableOn (by norm_num) _ (oldsub (init x hx))),
      Calc.partialV_congr hagree.2.1 (init x hx)]
    exact (hmember _ he₀).2.1 _ (init x hx)
  have hcmp (n : ℕ) : ∀ p ∈ Q n, 0 < partialV (Q n) (rn n) p := by
    intro p hp
    have hm : MapsTo (psh n) (Q n) (E (εn n)) := by
      intro z hz
      exact ⟨by dsimp [psh]; linarith [hz.1],by dsimp [psh,s]; linarith [hz.2.1],
        by dsimp [psh]; linarith [hz.2.2.1],by dsimp [psh,Hn] at *; linarith [hz.2.2.2]⟩
    rw [show partialV (Q n) (rn n) p = partialV (E (εn n)) (r (εn n)) (psh n p) from
      bndShift_partial (sh n).1.2.1
        ((hmember _ (hen n)).1.2.2.2.1.differentiableOn (by norm_num)) hm hp (0,1)]
    exact (hmember _ (hen n)).2.1 _ (hm hp)
  let Rn := fun n x => rn n (a-s n,x)
  let fn := fun n x => φn n (a-s n,x)
  let Jn := fun n => Icc (a-s n) (Hn n)
  have here (n : ℕ) : MapsTo (fun v => (a-s n,v)) (Jn n) (Q n) :=
    fun _ hv => ⟨le_rfl,(by linarith [hl n] : a-s n ≤ t),hv.1,hv.2⟩
  have hrz : r₀ (a,a) = 0 := (hcen₀' a (oldsub (init a ⟨le_rfl,(hat.trans htH).le⟩))).1
  have hm₀ : ρ < r₀ (a,H) := by
    rw [hagree.2.1 (init H ⟨(hat.trans htH).le,le_rfl⟩)]
    exact (hmember _ he₀).2.2.2.2
  have hlimit := bndThmp_moving_initial_cone_limit (m := t) hat htH hσ hρ hat htH.le
    (fun n => by linarith [hh n]) (fun n => ⟨by linarith [hl n],by linarith [hl n]⟩) hs
    hsol₀.2.1 (hsol₀.2.2.2.1.of_le (by norm_num)) (hsol₀.2.2.2.2.1.of_le (by norm_num))
    hpr hrz hm₀ (by
      intro n
      have hR : ContDiffOn ℝ 3 (Rn n) (Jn n) :=
        ((sh n).1.2.2.2.1.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).comp
          (contDiffOn_const.prodMk contDiffOn_id) (here n)
      have hf : ContDiffOn ℝ 2 (fn n) (Jn n) :=
        ((sh n).1.2.2.2.2.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp
          (contDiffOn_const.prodMk contDiffOn_id) (here n)
      refine ⟨hR,hf,?_,((sh n).2.2 _ (here n ⟨le_rfl,by linarith [hl n,hh n]⟩)).1,?_⟩
      · intro x hx
        change 0 < derivWithin (fun v => rn n (a-s n,v)) (Jn n) x
        rw [(GammaCe.trace_hasDerivWithinAt (here n)
          ((sh n).1.2.2.2.1.differentiableOn (by norm_num) _ (here n hx))).derivWithin
          (uniqueDiffOn_Icc (by linarith [hl n,hh n] : a-s n < Hn n) x hx)]
        exact hcmp n _ (here n hx)
      · change ρ ≤ r (εn n) (a-s n+s n,Hn n+s n)
        simpa only [Hn,sub_add_cancel] using (hmember _ (hen n)).2.2.2.2.le) hcones
  refine hlimit.congr (fun n => ?_)
  apply bnc07_ckNorm_congr
  intro x hx
  have hrdata (v : ℝ) : Rn n v = r (εn n) (a,v+s n) := by simp [Rn,rn,psh]
  have hfdata (v : ℝ) : fn n v = φ (εn n) (a,v+s n) := by simp [fn,φn,psh]
  have hchart : MapsTo (fun v => v-s n) (Icc a (Y (εn n))) (Jn n) :=
    fun _ hv => ⟨sub_le_sub_right hv.1 _,sub_le_sub_right hv.2 _⟩
  have hrad (ε : ℝ) (he : ε ∈ Icc εa εb) := bndThmp_member_radial (hal _ he) (htop _ he)
    hρ (hmember _ he).2.2.2.2 (hmember _ he).1 ((hmember _ he).2.2.1 a ⟨le_rfl,(hal _ he).le⟩).1
    (hmember _ he).2.1
  have hMono : InjOn (Rn n) (Jn n) := by
    have htr : MapsTo (fun v => (v+s n)) (Jn n) (Icc a (Y (εn n))) := by
      intro v hv
      change v ∈ Icc (a-s n) (Y (εn n)-s n) at hv
      exact ⟨by linarith [hv.1],by linarith [hv.2]⟩
    intro u hu v hv he
    rw [hrdata,hrdata] at he
    exact add_right_cancel ((hrad _ (hen n)).1.injOn (htr hu) (htr hv) he)
  have hsame := bndThmp_radial_datum_reparam (φI := fun v => φ (εn n) (a,v)) (φJ := fn n)
    hchart (fun _ hx => (hrad _ (hen n)).2.1.surjOn
      ⟨hx.1,hx.2.trans (hmember _ (hen n)).2.2.2.2.le⟩) hMono
    (fun v _ => by simp [hrdata,Function.comp_apply])
    (fun v _ => by simp [hfdata,Function.comp_apply]) hx
  have href : coneDatum a a H r₀ φ₀ x = coneDatum a a H (r ε₀) (φ ε₀) x := by
    have hEq (v : ℝ) (hv : v ∈ Icc a H) : r₀ (a,v) = r ε₀ (a,v) := hagree.2.1 (init v hv)
    have hP (v : ℝ) (hv : v ∈ Icc a H) : φ₀ (a,v) = φ ε₀ (a,v) := hagree.2.2 (init v hv)
    have hI : InjOn (fun v => r₀ (a,v)) (Icc a H) := by
      intro u hu v hv he
      change r₀ (a,u) = r₀ (a,v) at he
      rw [hEq u hu,hEq v hv] at he
      exact (hrad _ he₀).1.injOn hu hv he
    exact bndThmp_radial_datum_reparam
      (φI := fun v => φ ε₀ (a,v)) (φJ := fun v => φ₀ (a,v))
      (show MapsTo id (Icc a H) (Icc a H) from fun _ hv => hv)
      (fun _ hv => (hrad _ he₀).2.1.surjOn ⟨hv.1,hv.2.trans (hmember _ he₀).2.2.2.2.le⟩)
      hI (fun _ hv => hEq _ hv) (fun _ hv => hP _ hv) hx
  exact congrArg₂ (· - ·) hsame href

end CriticalCollapse.Cond
