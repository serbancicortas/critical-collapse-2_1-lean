module

public import CriticalCollapse.Proofs.BnChainC.CentreIdentification
public import CriticalCollapse.Proofs.BnChainC.NearCentre
public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Proofs.Gcc258.BncRoot
public import CriticalCollapse.Proofs.Core239.IntervalTranslation

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Elem BnChainC CentreExt Gcc258 Core239 Loc4 GtCt14 Bnc238

/-- Graph node BNC09-06.
In the fixed left substrip, a point and its projection to the moving
left strip lie in admissible triangles of the same width. Both the two
triangle starts and the two normalized evaluation points approach each
other uniformly. The comparison includes points on the limiting seam
and on the initial edge. -/
theorem bnc0906_clamped_left_triangles
    {a εa εb ε₀ d δ : ℝ} {εn : ℕ → ℝ}
    (hεa : 0 < εa) (hε₀ : ε₀ ∈ Icc εa εb) (hd : 0 < d)
    (hδ : δ ≤ uEps εb-a)
    (hmem : ∀ k, εn k ∈ Icc εa εb) (hl : Tendsto εn atTop (𝓝 ε₀)) :
    let L := leftStrip a (uEps ε₀) δ ∩ {p | p.1 ≤ uEps ε₀-d/2}
    ∀ᶠ k in atTop, ∀ p ∈ L,
      let ck := uEps (εn k)
      let c₀ := uEps ε₀
      let sk := min p.1 (ck-δ)
      let s₀ := min p.1 (c₀-δ)
      let pk := (p.1,min p.2 ck)
      let vk := (pk.1-sk,pk.2-sk)
      let v₀ := (p.1-s₀,p.2-s₀)
      a ≤ sk ∧ sk+δ ≤ ck ∧ a ≤ s₀ ∧ s₀+δ ≤ c₀ ∧
      vk ∈ centreTriangle 0 δ ∧ v₀ ∈ centreTriangle 0 δ ∧
      |sk-s₀| ≤ |ck-c₀| ∧ dist vk v₀ ≤ 2*|ck-c₀| := by
  intro L
  have hSeq := tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall hmem⟩
  have hu := ((bn01_continuousOn.mono (fun _ h => hεa.trans_le h.1)) ε₀ hε₀).tendsto.comp hSeq
  have hnear : ∀ᶠ k in atTop, uEps ε₀-d/2 < uEps (εn k) :=
    hu.eventually (lt_mem_nhds (by linarith))
  have hwidth (ε : ℝ) (hε : ε ∈ Icc εa εb) : δ ≤ uEps ε-a := by
    have he := hεa.trans_le hε.1
    have hh := bn01_strictAntiOn.antitoneOn he (he.trans_le hε.2) hε.2
    linarith
  filter_upwards [hnear] with k hk p hp
  intro ck c₀ sk s₀ pk vk v₀
  obtain ⟨⟨⟨ha,huv,hv⟩,hw⟩,hgap⟩ := hp
  have hck : p.1 ≤ ck := hgap.trans hk.le
  have hpk : pk ∈ centreTriangle a ck := ⟨ha,le_min huv hck,min_le_right _ _⟩
  have hpkWidth : pk.2-pk.1 ≤ δ :=
    (sub_le_sub_right (min_le_left p.2 ck) _).trans hw
  obtain ⟨hsk,hkTop,hkTri,_⟩ := bnc0901B_cover (hwidth _ (hmem k)) hpk hpkWidth
  obtain ⟨hs₀,h₀Top,h₀Tri,_⟩ := bnc0901B_cover (hwidth _ hε₀)
    (show p ∈ centreTriangle a c₀ from ⟨ha,huv,hv⟩) hw
  have hNorm {s : ℝ} {x : ℝ × ℝ} (hx : x ∈ centreTriangle s (s+δ)) :
      (x.1-s,x.2-s) ∈ centreTriangle 0 δ :=
    ⟨by linarith [hx.1],by linarith [hx.2.1],by linarith [hx.2.2]⟩
  have hmin (x y z : ℝ) : |min x y-min x z| ≤ |y-z| := by
    simpa only [sub_self,abs_zero,max_eq_right (abs_nonneg (y-z))] using
      abs_min_sub_min_le_max x y x z
  have hstart : |sk-s₀| ≤ |ck-c₀| := by
    have H := hmin p.1 (ck-δ) (c₀-δ)
    have he : ck-δ-(c₀-δ)=ck-c₀ := by ring
    rwa [he] at H
  have hout : |pk.2-p.2| ≤ |ck-c₀| := by
    have H := hmin p.2 ck c₀
    rwa [min_eq_left hv] at H
  refine ⟨hsk,hkTop,hs₀,h₀Top,hNorm hkTri,hNorm h₀Tri,hstart,?_⟩
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
  have he1 : vk.1-v₀.1 = -(sk-s₀) := by dsimp [vk,v₀,pk]; ring
  have he2 : vk.2-v₀.2 = (pk.2-p.2)-(sk-s₀) := by dsimp [vk,v₀]; ring
  constructor
  · rw [he1,abs_neg]
    linarith [abs_nonneg (ck-c₀)]
  · rw [he2]
    exact (abs_sub _ _).trans (by linarith)

/-- Graph node BNC09-06.
The actual logarithmic data on the two admissible triangles used to
compare points of the fixed substrip converge in the normalized C2
norm, uniformly along the entire substrip. -/
theorem bnc0906_clamped_left_centre_norm
    {q a εa εb ε₀ d δ : ℝ} {εn : ℕ → ℝ}
    (hεa : 0 < εa) (hε₀ : ε₀ ∈ Icc εa εb) (hd : 0 < d) (hδ : 0 < δ)
    (hw : δ ≤ uEps εb-a)
    (hmem : ∀ k, εn k ∈ Icc εa εb) (hl : Tendsto εn atTop (𝓝 ε₀)) :
    let L := leftStrip a (uEps ε₀) δ ∩ {p | p.1 ≤ uEps ε₀-d/2}
    let s := fun ε (p : ℝ × ℝ) => min p.1 (uEps ε-δ)
    ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ∀ p ∈ L,
      fC2Norm 0 δ (fun t => bncCentreDatum q (εn k) (s (εn k) p+t) -
        bncCentreDatum q ε₀ (s ε₀ p+t)) < η := by
  intro L s η hη
  let J := Icc εa εb
  let K := J ×ˢ Icc a (uEps εa)
  let F := fun ε s t => bncCentreDatum q ε (s+t)
  let Q := fun ε => (1-ε)*q
  let G := fun (j : ℕ) (x : ℝ × ℝ) => match j with
    | 0 => -(Q x.1) * Real.log (-x.2)
    | 1 => -(Q x.1) / x.2
    | _ => Q x.1 / x.2^2
  have hq : ContinuousOn (fun x : ℝ × ℝ => Q x.1) K :=
    (continuousOn_const.sub continuousOn_fst).mul continuousOn_const
  have hneg (x : ℝ × ℝ) (hx : x ∈ K) : x.2 < 0 := hx.2.2.trans_lt (uEps_neg hεa)
  have hG (j : ℕ) (hj : j ≤ 2) : ContinuousOn (G j) K := by
    interval_cases j
    · exact hq.neg.mul (continuousOn_snd.neg.log (fun x hx => (neg_pos.mpr (hneg x hx)).ne'))
    · exact hq.neg.div continuousOn_snd (fun x hx => (hneg x hx).ne)
    · exact hq.div (continuousOn_snd.pow 2) (fun x hx => pow_ne_zero _ (hneg x hx).ne)
  have hpoint {ε u t : ℝ} (hε : ε ∈ J) (ha : a ≤ u) (hu : u+δ ≤ uEps ε)
      (ht : t ∈ Icc 0 δ) : (ε,u+t) ∈ K := by
    have hmono := bn01_strictAntiOn.antitoneOn hεa (hεa.trans_le hε.1) hε.1
    exact ⟨hε,⟨by linarith [ht.1],by linarith [ht.2]⟩⟩
  have hreg (ε u : ℝ) (ha : u+δ ≤ uEps ε) (hε : ε ∈ J) :
      ContDiffOn ℝ 2 (F ε u) (Icc 0 δ) := by
    refine contDiffOn_const.mul ((contDiffOn_const.add contDiffOn_id).neg.log ?_)
    intro t ht
    change -(u+t) ≠ 0
    exact (neg_pos.mpr (by linarith [ht.2,uEps_neg (hεa.trans_le hε.1)])).ne'
  have hjet (ε u : ℝ) (ha : u+δ ≤ uEps ε) (hε : ε ∈ J)
      (j : ℕ) (hj : j ≤ 2) (t : ℝ) (ht : t ∈ Icc 0 δ) :
      iteratedDerivWithin j (F ε u) (Icc 0 δ) t = G j (ε,u+t) := by
    rw [interval_deriv_shift]
    have h := bnc0901S_logJets (q := Q ε) hδ
      (ha.trans_lt (uEps_neg (hεa.trans_le hε.1))) j (by omega)
      (show u+t ∈ Icc u (u+δ) from ⟨by linarith [ht.1],by linarith [ht.2]⟩)
    have he : bncCentreDatum q ε = (fun x => -Q ε * Real.log (-x)) := by
      funext x
      unfold bncCentreDatum
      dsimp [Q]
    rw [he]
    interval_cases j <;> exact h
  have hSeq := tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall hmem⟩
  have hu := ((bn01_continuousOn.mono (fun _ h => hεa.trans_le h.1)) ε₀ hε₀).tendsto.comp hSeq
  have hnear := bnc0906_clamped_left_triangles hεa hε₀ hd hw hmem hl
  have hclose (j : ℕ) (hj : j ≤ 2) :
      ∀ᶠ k in atTop, ∀ p ∈ L, ∀ t ∈ Icc 0 δ,
        |G j (εn k,s (εn k) p+t)-G j (ε₀,s ε₀ p+t)| ≤ η/2 := by
    have hC := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (hG j hj)
    obtain ⟨ρ,hρ,hclose⟩ := Metric.uniformContinuousOn_iff.mp hC (η/2) (half_pos hη)
    filter_upwards [Metric.tendsto_nhds.mp hl ρ hρ,Metric.tendsto_nhds.mp hu ρ hρ,hnear]
      with k hk hku hgeo p hp t ht
    obtain ⟨ha,hak,hb,hbk,_,_,hs,_⟩ := hgeo p hp
    have hdist : dist (εn k,s (εn k) p+t) (ε₀,s ε₀ p+t) < ρ := by
      simp only [Prod.dist_eq,Real.dist_eq,add_sub_add_right_eq_sub,max_lt_iff]
      exact ⟨hk,hs.trans_lt hku⟩
    have hh := hclose _ (hpoint (hmem k) ha hak ht) _ (hpoint hε₀ hb hbk ht) hdist
    simpa only [Real.dist_eq] using hh.le
  filter_upwards [hnear,hclose 0 (by omega),hclose 1 (by omega),hclose 2 (by omega)]
    with k hgeo hk0 hk1 hk2 p hp
  obtain ⟨_,hak,_,hbk,_,_,_,_⟩ := hgeo p hp
  refine (fC2Norm_le_of_pointwise (half_pos hη).le ?_).trans_lt (half_lt_self hη)
  intro j hj t ht
  simp only [zero_add] at ht ⊢
  change |iteratedDerivWithin j (F (εn k) (s (εn k) p) - F ε₀ (s ε₀ p)) (Icc 0 δ) t| ≤ η/2
  rw [iteratedDerivWithin_sub ht (uniqueDiffOn_Icc hδ)
    (((hreg _ _ hak (hmem k)).of_le (by exact_mod_cast hj)) t ht)
    (((hreg _ _ hbk hε₀).of_le (by exact_mod_cast hj)) t ht),
    hjet _ _ hak (hmem k) j hj t ht,hjet _ _ hbk hε₀ j hj t ht]
  interval_cases j
  · exact hk0 p hp t ht
  · exact hk1 p hp t ht
  · exact hk2 p hp t ht

end CriticalCollapse.BnChainD
