module

public import CriticalCollapse.Proofs.LocRi191.Backward
public import CriticalCollapse.Proofs.Ri211.BndPos
public import CriticalCollapse.Proofs.Bnc181.RpLoc
public import CriticalCollapse.Proofs.Model2.DiffeoOf

@[expose] public section
namespace CriticalCollapse.NonColl

open Set Geom LocRi191

/-- Graph node BN-10(iv) (BRANCH-NEGATIVE L.323–326): the initial-cone radius
of a full backward development is a C4 increasing bijection onto its radial
image. The outgoing cone expansion propagates backwards via BND-POS and
centre normalization. The member datum is the scalar evaluated at the
inverse radius coordinate. -/
theorem bn10_radialParametrization_of_fullBackwardDevelopment
    {Λ a t b z : ℝ} {centreDatum : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a t b) (dataM a t b) centerLine
      centreDatum Ωd rd φd)
    (hΛ : Λ ≤ 0) (hat : a < t) (htb : t < b) (haz : a < z) (hzb : z ≤ b)
    (hfull : d.domain = kM a t b)
    (hcone : ∀ v ∈ Icc t b, 0 < derivWithin (fun s => rd (t,s)) (Icc t b) v) :
    let radius := fun v => d.radius (a,v)
    let I := Icc a z
    let J := Icc 0 (radius z)
    let ξ := Function.invFunOn radius I
    ContDiffOn ℝ 4 radius I ∧
    StrictMonoOn radius I ∧
    BijOn radius I J ∧
    InvOn ξ radius I J ∧
    MapsTo ξ J I ∧
    ContDiffOn ℝ 4 ξ J ∧
    ContDiffOn ℝ 3 (fun ρ => d.scalar (a,ξ ρ)) J := by
  let I := Icc a z
  let K := kM a t b
  let radius := fun v => d.radius (a,v)
  have hs : IsDoubleNullSolution 3 Λ K d.lapse d.radius d.scalar := by simpa only [hfull] using d.solution
  have hr1 : ContDiffOn ℝ 1 d.radius K := hs.2.2.2.1.of_le (by norm_num)
  have hdiff := hr1.differentiableOn one_ne_zero
  have hcentre (x : ℝ) (hx : (x,x) ∈ K) :
      d.radius (x,x) = 0 ∧ partialV K d.radius (x,x) = 1/2 := by
    have hd := d.centre (x,x) ⟨hfull.symm ▸ hx, rfl⟩
    rw [hfull] at hd
    exact ⟨hd.1,hd.2.1⟩
  have htop : MapsTo (fun v => (t,v)) (Icc t b) K :=
    fun v hv => ⟨hat.le,le_rfl,hv.1,hv.2⟩
  have htopEq : EqOn (fun v => d.radius (t,v)) (fun v => rd (t,v)) (Icc t b) := by
    intro v hv
    exact d.data.2.1 (show (t,v) ∈ dataM a t b from Or.inr ⟨rfl,hv⟩)
  have htopPos (v : ℝ) (hv : v ∈ Icc t b) : 0 < partialV K d.radius (t,v) := by
    have hslice := Bnc181.hasDerivWithinAt_slice_v (hdiff _ (htop hv)) htop
    rw [← hslice.derivWithin (uniqueDiffOn_Icc htb v hv), derivWithin_congr htopEq (htopEq hv)]
    exact hcone v hv
  have hmap : MapsTo (fun v => (a,v)) I K :=
    fun v hv => ⟨le_rfl,hat.le,hv.1,hv.2.trans hzb⟩
  have hpos (v : ℝ) (hv : v ∈ I) : 0 < derivWithin radius I v := by
    rw [(Bnc181.hasDerivWithinAt_slice_v (hdiff _ (hmap hv)) hmap).derivWithin
      (uniqueDiffOn_Icc haz v hv)]
    let w := min t v
    have haw : a ≤ w := le_min hat.le hv.1
    have hseg (s : ℝ) (hx : s ∈ Icc a w) : (s,v) ∈ K :=
      ⟨hx.1,hx.2.trans (min_le_left _ _),hx.2.trans (min_le_right _ _),hv.2.trans hzb⟩
    have hrad (s : ℝ) (hx : s ∈ Icc a w) : 0 ≤ d.radius (s,v) := by
      by_cases heq : s = v
      · subst s
        exact (hcentre _ (hseg _ hx)).1.ge
      · exact (d.positive _ (hfull.symm ▸ hseg _ hx) heq).le
    have hend : 0 < partialV K d.radius (w,v) := by
      rcases le_total t v with h | h
      · rw [show w = t from min_eq_left h]
        exact htopPos v ⟨h,hv.2.trans hzb⟩
      · have hw : w = v := min_eq_right h
        rw [hw, (hcentre v (hw ▸ hseg w ⟨haw,le_rfl⟩)).2]
        norm_num
    exact hend.trans_le (Ri211.bndPos_segment hs hΛ haw hseg hrad)
  have hzero : radius a = 0 := (hcentre a (hmap ⟨le_rfl,haz.le⟩)).1
  have hr : ContDiffOn ℝ 4 radius I := hs.2.2.2.1.comp (by fun_prop) hmap
  have hφ : ContDiffOn ℝ 3 (fun v => d.scalar (a,v)) I :=
    hs.2.2.2.2.1.comp (by fun_prop) hmap
  have hd := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    ordConnected_Icc ⟨a, ⟨le_rfl,haz.le⟩, z, ⟨haz.le,le_rfl⟩, haz.ne⟩
    hr (by norm_num) hpos
  have himage := hr.continuousOn.image_Icc_of_monotoneOn haz.le hd.strictMonoOn.monotoneOn
  rw [hzero] at himage
  have hbij : BijOn radius I (Icc 0 (radius z)) := by
    rw [← himage]
    exact ⟨hd.mapsTo, hd.strictMonoOn.injOn, surjOn_image _ _⟩
  have hinv : ContDiffOn ℝ 4 (Function.invFunOn radius I) (Icc 0 (radius z)) :=
    himage ▸ hd.contDiffOn_inv
  have hmaps := hbij.surjOn.mapsTo_invFunOn
  exact ⟨hr,hd.strictMonoOn,hbij,hbij.invOn_invFunOn,hmaps,hinv,
    hφ.comp (hinv.of_le (by norm_num)) hmaps⟩

/-- Graph node BN-05e (BNASM-CLOSE §5.2): the radial derivatives of a
regional trace pulled back from the full backward development equal the
within-domain derivatives of the induced full-cone datum. The regional
outgoing chart may differ from the full chart. The identity holds at
both endpoints of any nondegenerate regional radial interval. -/
theorem bn05e_regionalRadialJets_of_fullBackwardDevelopment
    {Λ a t b z lo hi : ℝ} {centreDatum : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a t b) (dataM a t b) centerLine
      centreDatum Ωd rd φd)
    (hΛ : Λ ≤ 0) (hat : a < t) (htb : t < b) (haz : a < z) (hzb : z ≤ b)
    (hfull : d.domain = kM a t b)
    (hcone : ∀ v ∈ Icc t b, 0 < derivWithin (fun s => rd (t,s)) (Icc t b) v)
    {S : Set ℝ} {chart : ℝ → ℝ} (hchart : MapsTo chart S (Icc a z))
    (hlohi : lo < hi) (himage : (fun x => d.radius (a,chart x)) '' S = Icc lo hi) :
    let radius := fun v => d.radius (a,v)
    let ξ := Function.invFunOn radius (Icc a z)
    let ξregion := Function.invFunOn (fun x => radius (chart x)) S
    ∀ j ≤ 3, ∀ ρ ∈ Icc lo hi,
      iteratedDerivWithin j (fun q => d.scalar (a,chart (ξregion q))) (Icc lo hi) ρ =
        iteratedDerivWithin j (fun q => d.scalar (a,ξ q)) (Icc 0 (radius z)) ρ := by
  let radius := fun v => d.radius (a,v)
  let ξ := Function.invFunOn radius (Icc a z)
  let localRadius := fun x => radius (chart x)
  let ξregion := Function.invFunOn localRadius S
  let datum := fun q => d.scalar (a,ξ q)
  obtain ⟨_,_,hbij,hinv,_,_,hd⟩ := bn10_radialParametrization_of_fullBackwardDevelopment
    d hΛ hat htb haz hzb hfull hcone
  have hsub : Icc lo hi ⊆ Icc 0 (radius z) := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := himage.symm ▸ hq
    exact hbij.mapsTo (hchart hx)
  have hJ : 0 < radius z := lt_of_le_of_lt (hsub ⟨le_rfl,hlohi.le⟩).1
    (hlohi.trans_le (hsub ⟨hlohi.le,le_rfl⟩).2)
  have htrace : EqOn (fun q => d.scalar (a,chart (ξregion q))) datum (Icc lo hi) := by
    intro q hq
    obtain ⟨hx,hxRadius⟩ := Function.invFunOn_pos (himage.symm ▸ hq : q ∈ localRadius '' S)
    have hleft := hinv.1 (hchart hx)
    change ξ (localRadius (ξregion q)) = chart (ξregion q) at hleft
    change localRadius (ξregion q) = q at hxRadius
    rw [hxRadius] at hleft
    exact congrArg (fun v => d.scalar (a,v)) hleft.symm
  change ∀ j : ℕ, j ≤ 3 → ∀ ρ ∈ Icc lo hi,
    iteratedDerivWithin j (fun q => d.scalar (a,chart (ξregion q))) (Icc lo hi) ρ =
      iteratedDerivWithin j datum (Icc 0 (radius z)) ρ
  intro j hj ρ hρ
  have hdj : ContDiffOn ℝ j datum (Icc 0 (radius z)) := hd.of_le (by exact_mod_cast hj)
  calc
    _ = iteratedDerivWithin j datum (Icc lo hi) ρ := iteratedDerivWithin_congr htrace hρ
    _ = _ := by
      simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      rw [iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hlohi) (uniqueDiffOn_Icc hJ) hdj hρ]

end CriticalCollapse.NonColl
