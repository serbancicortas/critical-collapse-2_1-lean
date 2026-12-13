module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.IncomingRadius
public import CriticalCollapse.Proofs.RiiEps.BackgroundShift
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.MatchingData
import CriticalCollapse.Proofs.Eps290.Approximate
import CriticalCollapse.Proofs.RiiOwnerA.ContinuationGeometry

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 Elem FirstStripCorrected

/-- The fixed background profile represents the physical scalar and its two
Bondi derivatives on the entire incoming physical cone, including its centre. -/
theorem firstStrip_physicalBackgroundProfile {n : ℕ} (hn : 4 ≤ n)
    {Λ a V₀ Cbg : ℝ} (hΛ : Λ < 0) (ha : a < 0) (hV₀ : 0 < V₀)
    {Ω r φ ΩV rV φV : ℝ × ℝ → ℝ}
    (hBg : IsSection3to5Background n (b0c n) Λ a V₀ Cbg Ω r φ ΩV rV φV)
    (hD : regionI (b0c n) Λ a ∪ regionII (b0c n) Λ a = b0D a) :
    let D := regionI (b0c n) Λ a ∪ regionII (b0c n) Λ a
    let R := fun q : ℝ × ℝ => if q.2 < 0 then r (q.1,b0vOfV n q.2) else rV q
    let F := fun q : ℝ × ℝ => if q.2 < 0 then φ (q.1,b0vOfV n q.2) else φV q
    let J := Icc 0 (rV (a,V₀))
    let f := RiiEps.backgroundConeData n a V₀ R F
    0 < rV (a,V₀) ∧ ContDiffOn ℝ 3 f J ∧
    (∃ B > 0, ∀ j ≤ 3, ∀ ρ ∈ J, |iteratedDerivWithin j f J ρ| ≤ B) ∧
    ∀ v, (a,v) ∈ D → r (a,v) ∈ J ∧ f (r (a,v)) = φ (a,v) ∧
      iteratedDerivWithin 1 f J (r (a,v)) = bondiDr1 D r φ (a,v) ∧
      iteratedDerivWithin 2 f J (r (a,v)) = bondiDr2 D r φ (a,v) := by
  intro D R F J f
  have hDom : D = b0D a := hD
  let L := b0VGamma n a
  let I := Icc L V₀
  have hLV : L < V₀ := (b0Vchart_neg ha).trans hV₀
  have htop : R (a,V₀) = rV (a,V₀) := ite_eq_right (not_lt.mpr hV₀.le)
  obtain ⟨B,hB,_,_,hs,hBounds,_,_,_,hm,hinv⟩ :=
    firstStrip_frozenIncomingConeData hn hΛ ha hV₀ hBg hD
  change ContDiffOn ℝ 3 f (Icc 0 (R (a,V₀))) at hs
  change ∀ j : ℕ, j ≤ 3 → ∀ ρ ∈ Icc 0 (R (a,V₀)), |iteratedDerivWithin j f (Icc 0 (R (a,V₀))) ρ| ≤ B at hBounds
  rw [htop] at hs hBounds
  obtain ⟨_,_,_,_,_,hc,hphys,_⟩ := firstStrip_fullConeBackground hn hΛ ha hV₀ hBg hD
  have hc0 : R (a,L) = 0 := (hc.1 (a,a) ⟨le_rfl,le_rfl,ha⟩).2.mpr rfl
  have hL : L ∈ I := ⟨le_rfl,hLV.le⟩
  have hV : V₀ ∈ I := ⟨hLV.le,le_rfl⟩
  have hEnd : 0 < rV (a,V₀) := hc0 ▸ htop ▸ hm hL hV hLV
  have hValue (v : ℝ) (hv : (a,v) ∈ b0D a) :
      r (a,v) ∈ J ∧ f (r (a,v)) = φ (a,v) := by
    have hW : b0Vchart n v ∈ I := ⟨(b0Vchart_le_iff (by omega) ha hv.2.2).mpr hv.2.1,
      (b0Vchart_neg hv.2.2).le.trans hV₀.le⟩
    obtain ⟨_,hr,hφ⟩ := hphys (a,v) hv
    change R (a,b0Vchart n v) = r (a,v) at hr
    rw [← hr]
    exact ⟨⟨hc0 ▸ hm.monotoneOn hL hW hW.1, htop ▸ hm.monotoneOn hW hV hW.2⟩,
      (hinv _ hW).trans hφ⟩
  refine ⟨hEnd,hs,⟨B,hB,hBounds⟩,?_⟩
  intro v hv
  have hv' : (a,v) ∈ b0D a := hDom ▸ hv
  let b := v/2
  have hseg : ∀ x ∈ Icc a b, (a,x) ∈ D := fun x hx => hDom.symm ▸
    (show (a,x) ∈ b0D a from ⟨le_rfl,hx.1,hx.2.trans_lt (show b < 0 by dsimp [b]; linarith only [hv'.2.2])⟩)
  have hab : a < b := hv'.2.1.trans_lt (by dsimp [b]; linarith only [hv'.2.2])
  have hvI : v ∈ Icc a b := ⟨hv'.2.1,by dsimp [b]; linarith only [hv'.2.2]⟩
  have hsD := hBg.1 3 (by decide)
  have H := firstStrip_profileBondiJets hab hsD.2.1 (uniqueDiffOn_Icc hEnd) hseg
    (hsD.2.2.2.1.of_le (by norm_num)) (hsD.2.2.2.2.1.of_le (by norm_num))
    hBg.2.2.2.2.2.1 (hs.of_le (by norm_num))
    (fun x hx => (hValue x (hDom ▸ hseg x hx)).1)
    (fun x hx => (hValue x (hDom ▸ hseg x hx)).2) v hvI
  exact ⟨(hValue v hv').1,(hValue v hv').2,H⟩

/-- Integrate a difference estimate per unit radius along an incoming ray. -/
private theorem incomingVariation {l v A : ℝ} {g R dg dR : ℝ → ℝ}
    (hlv : l ≤ v)
    (hg : ∀ w ∈ Icc l v, HasDerivWithinAt g (dg w) (Icc l v) w)
    (hr : ∀ w ∈ Icc l v, HasDerivWithinAt R (dR w) (Icc l v) w)
    (hb : ∀ w ∈ Icc l v, |dg w| ≤ A * dR w) :
    |g v - g l| ≤ A * (R v - R l) := by
  have mono {f df : ℝ → ℝ} (hd : ∀ w ∈ Icc l v, HasDerivWithinAt f (df w) (Icc l v) w)
      (hpos : ∀ w ∈ Icc l v, 0 ≤ df w) : f l ≤ f v :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc l v)
      (fun w hw => (hd w hw).continuousWithinAt)
      (fun w hw => (hd w (interior_subset hw)).mono interior_subset)
      (fun w hw => hpos w (interior_subset hw)) ⟨le_rfl,hlv⟩ ⟨hlv,le_rfl⟩ hlv
  have hp := mono (fun w hw => ((hr w hw).const_mul A).add (hg w hw))
    (fun w hw => by linarith only [(abs_le.mp (hb w hw)).1])
  have hm := mono (fun w hw => ((hr w hw).const_mul A).sub (hg w hw))
    (fun w hw => sub_nonneg.mpr (abs_le.mp (hb w hw)).2)
  change A*R l + g l ≤ A*R v + g v at hp
  change A*R l - g l ≤ A*R v - g v at hm
  exact abs_le.mpr ⟨by linarith only [hp],by linarith only [hm]⟩

private theorem incomingShift {A X Y ε B C K : ℝ} (he : 0 ≤ ε)
    (hpair : |A - (1-ε)*X| ≤ C*ε) (hshift : |X-Y| ≤ B*(K*ε)) (hX : |X| ≤ B) :
    |A-Y| ≤ (C+B*K+B)*ε := by
  calc
    |A-Y| = |(A-(1-ε)*X) + (X-Y) - ε*X| := by congr 1; ring
    _ ≤ |A-(1-ε)*X| + |X-Y| + |ε*X| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [abs_mul,abs_of_nonneg he]
      linarith only [hpair,hshift,mul_le_mul_of_nonneg_left hX he]

/-- Equal-radius comparison from the printed same-label radius and Bondi
bounds and the scalar matching datum. The interval of integration stops at
the comparison point, so the background profile is evaluated only at radii
between zero and the matched radius. -/
theorem firstStrip_incomingComparison_of_printedRows
    {D Db : Set (ℝ × ℝ)} {Λ u l b H B K C ε : ℝ}
    {Ωe re φe r φ : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
    (hH : 0 < H) (hB : 0 ≤ B) (hK : 0 ≤ K) (hC : 0 ≤ C) (he : 0 ≤ ε)
    (hs : IsDoubleNullSolution 3 Λ D Ωe re φe)
    (hpos : ∀ p ∈ D, 0 < partialV D re p)
    (hseg : ∀ w ∈ Icc l b, (u,w) ∈ D ∧ (u,w) ∈ Db ∧ 0 ≤ re (u,w))
    (hf : ContDiffOn ℝ 3 f (Icc 0 H))
    (hsize : ∀ i ≤ 3, ∀ ρ ∈ Icc 0 H, |iteratedDerivWithin i f (Icc 0 H) ρ| ≤ B)
    (hbg : ∀ w, (u,w) ∈ Db → r (u,w) ∈ Icc 0 H ∧ f (r (u,w)) = φ (u,w) ∧
      iteratedDerivWithin 1 f (Icc 0 H) (r (u,w)) = bondiDr1 Db r φ (u,w) ∧
      iteratedDerivWithin 2 f (Icc 0 H) (r (u,w)) = bondiDr2 Db r φ (u,w))
    (hanchor : |φe (u,l) - (1-ε)*φ (u,l)| ≤ C*ε)
    (hpair : ∀ w ∈ Icc l b, |re (u,w) - r (u,w)| ≤ K*ε ∧
      |bondiDr1 D re φe (u,w) - (1-ε)*bondiDr1 Db r φ (u,w)| ≤ C*ε ∧
      |bondiDr2 D re φe (u,w) - (1-ε)*bondiDr2 Db r φ (u,w)| ≤ C*ε) :
    let M := (C+B*K+B)*(1+H)
    ∀ v v', v ∈ Icc l b → (u,v') ∈ Db → re (u,v) = r (u,v') →
      |φe (u,v) - φ (u,v')| ≤ M*ε ∧
      |bondiDr1 D re φe (u,v) - bondiDr1 Db r φ (u,v')| ≤ M*ε ∧
      |bondiDr2 D re φe (u,v) - bondiDr2 Db r φ (u,v')| ≤ M*ε := by
  intro M v v' hv hv' heq
  let J := Icc 0 H
  let I := Icc l v
  let R := fun w => re (u,w)
  let s := fun w => partialV D re (u,w)
  let d := fun w => bondiDr1 D re φe (u,w) - derivWithin f J (R w)
  let g := fun w => φe (u,w) - f (R w)
  let A := C+B*K+B
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have sub : I ⊆ Icc l b := Icc_subset_Icc_right hv.2
  have hm : MapsTo (fun w => (u,w)) I D := fun w hw => (hseg w (sub hw)).1
  have hr (w : ℝ) (hw : w ∈ I) : HasDerivWithinAt R (s w) I w :=
    B0.hasDerivWithinAt_vslice (hs.2.2.2.1.differentiableOn (by norm_num) _ (hm hw)) hm
  have hmono : MonotoneOn R I := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun w hw => (hr w hw).continuousWithinAt)
    (fun w hw => (hr w (interior_subset hw)).mono interior_subset)
    (fun w hw => (hpos _ (hm (interior_subset hw))).le)
  have hvI : v ∈ I := ⟨hv.1,le_rfl⟩
  have hlI : l ∈ I := ⟨le_rfl,hv.1⟩
  obtain ⟨hvJ,hv0,hv1,hv2⟩ := hbg v' hv'
  have hmap : MapsTo R I J := fun w hw => ⟨(hseg w (sub hw)).2.2,
    (hmono hw hvI hw.2).trans (show R v ≤ H by change re (u,v) ≤ H; rw [heq]; exact hvJ.2)⟩
  have shift (w : ℝ) (hw : w ∈ I) (i : ℕ) (hi : i ≤ 2) (Z : ℝ)
      (hp : |Z - (1-ε)*iteratedDerivWithin i f J (r (u,w))| ≤ C*ε) :
      |Z - iteratedDerivWithin i f J (R w)| ≤ A*ε := by
    have hJ := (hbg w (hseg w (sub hw)).2.1).1
    have diff := RiiEps.background_shift hH (hmap hw) hJ hf hsize hi
    rw [abs_sub_comm (r (u,w)) (R w)] at diff
    exact incomingShift he hp (diff.trans (mul_le_mul_of_nonneg_left (hpair w (sub hw)).1 hB))
      (hsize i (by omega) _ hJ)
  have h1 (w : ℝ) (hw : w ∈ I) : |d w| ≤ A*ε := by
    dsimp only [d]
    rw [← iteratedDerivWithin_one]
    apply shift w hw 1 (by decide)
    rw [(hbg w (hseg w (sub hw)).2.1).2.2.1]
    exact (hpair w (sub hw)).2.1
  have h2 := shift v hvI 2 le_rfl (bondiDr2 D re φe (u,v)) (by
    rw [(hbg v (hseg v hv).2.1).2.2.2]
    exact (hpair v hv).2.2)
  have h0 : |g l| ≤ A*ε := by
    apply shift l hlI 0 (by decide)
    rw [iteratedDerivWithin_zero,(hbg l (hseg l (sub hlI)).2.1).2.1]
    exact hanchor
  have hd (w : ℝ) (hw : w ∈ I) : HasDerivWithinAt g (d w*s w) I w := by
    have hφ := B0.hasDerivWithinAt_vslice (hs.2.2.2.2.1.differentiableOn (by norm_num) _ (hm hw)) hm
    have hcomp := (hf.differentiableOn (by norm_num) _ (hmap hw)).hasDerivWithinAt.comp w (hr w hw) hmap
    have hp : s w ≠ 0 := (hpos _ (hm hw)).ne'
    have hjet : d w * s w = partialV D φe (u,w) - derivWithin f J (R w)*s w := by
      change (partialV D φe (u,w) / s w - _) * s w = _
      rw [sub_mul,div_mul_cancel₀ _ hp]
    rw [hjet]
    exact hφ.sub hcomp
  have hvar := incomingVariation hv.1 hd hr (fun w hw => by
    rw [abs_mul,abs_of_pos (hpos _ (hm hw))]
    exact mul_le_mul_of_nonneg_right (h1 w hw) (hpos _ (hm hw)).le)
  have hlen : R v - R l ≤ H := by linarith only [(hmap hvI).2,(hmap hlI).1]
  have hval : |g v| ≤ M*ε := calc
    |g v| = |(g v-g l)+g l| := by rw [sub_add_cancel]
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by
      change _ ≤ (A*(1+H))*ε
      linarith only [hvar,h0,mul_le_mul_of_nonneg_left hlen (mul_nonneg hA he)]
  have hle : A*ε ≤ M*ε := by
    apply mul_le_mul_of_nonneg_right _ he
    exact le_mul_of_one_le_right hA (by linarith only [hH])
  have hv1' := (h1 v hvI).trans hle
  have hv2' := h2.trans hle
  change |φe (u,v)-f (re (u,v))| ≤ M*ε at hval
  change |bondiDr1 D re φe (u,v)-derivWithin f J (re (u,v))| ≤ M*ε at hv1'
  rw [← iteratedDerivWithin_one] at hv1'
  change |bondiDr2 D re φe (u,v)-iteratedDerivWithin 2 f J (re (u,v))| ≤ M*ε at hv2'
  rw [heq,hv0] at hval
  rw [heq,hv1] at hv1'
  rw [heq,hv2] at hv2'
  exact ⟨hval,hv1',hv2'⟩


open NCData

/-- On the prescribed solution the radius row and the two printed scalar
Bondi rows imply the last conjunct of the frozen proposition, with one
constant chosen before epsilon. -/
theorem firstStrip_frozenIncomingComparison {n : ℕ} (hn : 4 ≤ n) {Λ η : ℝ}
    (hΛ : Λ < 0) (hη : η ∈ Ioc (0:ℝ) 1) (C : ℝ) (hC : 0 < C) :
    let c := b0c n
    ∃ U > 0, ∃ e > 0, ∀ a ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Cbg Ω r φ ΩV rV φV,
      IsSection3to5Background n c Λ a V₀ Cbg Ω r φ ΩV rV φV →
      ∃ C_in > 0, ∀ ε ∈ Ioo (0:ℝ) (min e (eps1 a)),
        let t := uEpsVal ε
        let d := (1-ε)*c
        let S := regionIIEpsS1Set c Λ a ε
        let D := regionIEpsSet c Λ a ε ∪ S
        let Db := regionI c Λ a ∪ regionII c Λ a
        ∀ Ωe re φe : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ D Ωe re φe → HasCenterData D (phiCenterLog d) Ωe re φe →
        (∀ v, (t,v) ∈ D → re (t,v) = r (t,v) ∧ φe (t,v) = (1-ε)*φ (t,v)) →
        (∀ p ∈ D, 0 < partialV D re p) →
        (∀ v, (a,v) ∈ S →
          |re (a,v)-r (a,v)| ≤ C*(ε*|a|^(c^2+2-η)) ∧
          |bondiDr1 D re φe (a,v) - (1-ε)*bondiDr1 Db r φ (a,v)| ≤
            C*(ε*|a|^(-1-η) + ε*|coordV n v| *|a|^(-10:ℝ)) ∧
          |bondiDr2 D re φe (a,v) - (1-ε)*bondiDr2 Db r φ (a,v)| ≤
            C*(ε*|a|^(-2-η) + ε*|coordV n v| *|a|^(-10:ℝ))) →
        ∀ v v', (a,v) ∈ S → (a,v') ∈ Db → re (a,v) = r (a,v') →
          |φe (a,v) - φ (a,v')| ≤ C_in*ε ∧
          |bondiDr1 D re φe (a,v) - bondiDr1 Db r φ (a,v')| ≤ C_in*ε ∧
          |bondiDr2 D re φe (a,v) - bondiDr2 Db r φ (a,v')| ≤ C_in*ε := by
  intro c
  obtain ⟨UM,hUM,eM,heM,A,hA,HM⟩ := firstStrip_prescribedMatchingDifferences hn hΛ hη
  obtain ⟨UG,hUG,HG⟩ := RiEps.epsilonRegion_uniform_order hn hΛ
  obtain ⟨UD,hUD,HD⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  let U := min UM (min UG UD)
  refine ⟨U,lt_min hUM (lt_min hUG.1 hUD),min eM (1/16),lt_min heM (by norm_num),?_⟩
  intro a ha V₀ hV₀ Cbg Ω r φ ΩV rV φV hBg
  have cone {z : ℝ} (h : U ≤ z) : a ∈ Ico (-z) 0 := ⟨(neg_le_neg h).trans ha.1,ha.2⟩
  have hc := b0c_sq_eq n hn
  have hDb : regionI c Λ a ∪ regionII c Λ a = b0D a := HD c hc a (cone (by simp [U,min_le_iff]))
  obtain ⟨hH,hf,⟨B,hB,hsize⟩,hjets⟩ := firstStrip_physicalBackgroundProfile hn hΛ ha.2 hV₀ hBg hDb
  let H := rV (a,V₀)
  let θ := η/(40*(n:ℝ))
  let δ := 1 + alphaC c / (2*c^2) - alphaC c
  let K := C*|a|^(c^2+2-η)
  let G := A*H*|a|^(δ-2*θ)
  let L := C*(|a|^(-1-η) + |a|^(-2-η) + |a|^(-10:ℝ))
  let P := G+L
  have hg : 0 ≤ G := mul_nonneg (mul_nonneg hA.le hH.le) (Real.rpow_nonneg (abs_nonneg _) _)
  have hL : 0 < L := by
    have hx : 0 < |a| := abs_pos.mpr ha.2.ne
    exact mul_pos hC (add_pos (add_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hx _))
      (Real.rpow_pos_of_pos hx _))
  have hP : 0 < P := add_pos_of_nonneg_of_pos hg hL
  have hK : 0 ≤ K := mul_nonneg hC.le (Real.rpow_nonneg (abs_nonneg _) _)
  refine ⟨(P+B*K+B)*(1+H),mul_pos (add_pos (add_pos_of_pos_of_nonneg hP (mul_nonneg hB.le hK)) hB)
    (add_pos one_pos hH),?_⟩
  intro ε he t d S D Db Ωe re φe hs hce htr hpos rows
  have cut {z : ℝ} (h : min eM (1/16:ℝ) ≤ z) : ε ∈ Ioo (0:ℝ) (min z (eps1 a)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ h)⟩
  obtain ⟨ht,hw,_⟩ := HG c hc a (cone (by simp [U,min_le_iff])) ε (cut (min_le_right _ _))
  have hI : regionIEps a (uEps ε) c Λ ε = regionIEpsSet c Λ a ε := by
    simp only [regionIEps,regionIEpsSet,Eps290.vCurveEps_eq_vCurve,cEps,uEpsVal,uEps]
  have hiD : regionIEps a (uEps ε) c Λ ε ⊆ D := hI ▸ subset_union_left
  let l := vCurve d Λ a
  let b := vCurve d Λ t
  have hal : a < l := by
    simpa only [l,d,Eps290.vCurveEps_eq_vCurve,cEps] using hw a ⟨le_rfl,ht.le⟩
  have hd : cEps c ε ≠ 0 := mul_ne_zero (by
    have he16 := (cut (min_le_right _ _)).2.trans_le (min_le_left _ _)
    linarith only [he16]) (b0Par_c_pos n hn).ne'
  have hb : b < 0 := by
    simpa only [b,d,t,uEpsVal,uEps,Eps290.vCurveEps_eq_vCurve,cEps] using
      (vCurveEps_neg c Λ ε (uEps ε) hΛ hd (uEps_neg he.1))
  have domEq : Db = b0D a := hDb
  have members (w : ℝ) (hw : w ∈ Icc l b) : (a,w) ∈ S ∧ (a,w) ∈ Db :=
    ⟨⟨le_rfl,ht.le,hw⟩, domEq.symm ▸ (show (a,w) ∈ b0D a from
      ⟨le_rfl,hal.le.trans hw.1,hw.2.trans_lt hb⟩)⟩
  have hlDb : (a,l) ∈ Db := by
    have hn' := vCurveEps_neg c Λ ε a hΛ hd ha.2
    rw [Eps290.vCurveEps_eq_vCurve] at hn'
    change (a,l) ∈ regionI c Λ a ∪ regionII c Λ a
    rw [hDb]
    exact ⟨le_rfl,hal.le,hn'⟩
  have anchor := (HM a (cone (min_le_left _ _)) Ω r φ (hDb ▸ hBg.1 3 (by decide))
    (hDb ▸ hBg.2.1) ε (cut (min_le_left _ _)) D Ωe re φe hiD hs hce
    (fun v hv => htr v (hiD hv)) a ⟨le_rfl,ht.le⟩).2.2.2.1
  rw [Eps290.vCurveEps_eq_vCurve] at anchor
  have hanch : |φe (a,l) - (1-ε)*φ (a,l)| ≤ P*ε := calc
    _ ≤ A*ε*r (a,l)*|a|^(δ-2*θ) := anchor
    _ ≤ G*ε := by
      have hh := mul_le_mul_of_nonneg_left (hjets l hlDb).1.2
        (mul_nonneg (mul_nonneg hA.le he.1.le) (Real.rpow_nonneg (abs_nonneg a) (δ-2*θ)))
      dsimp only [G,H]; linarith only [hh]
    _ ≤ P*ε := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL.le) he.1.le
  intro v v' hvS hv' eq
  refine firstStrip_incomingComparison_of_printedRows hH hB.le hK hP.le he.1.le
    hs hpos (fun w hw => ⟨Or.inr (members w hw).1,(members w hw).2,
      (hce.1 _ (Or.inr (members w hw).1)).1⟩) hf hsize hjets hanch ?_ v v' ⟨hvS.2.2.1,hvS.2.2.2⟩ hv' eq
  intro w hw
  obtain ⟨hr,h₁,h₂⟩ := rows w (members w hw).1
  have hx : |a| ≤ 1 := by
    rw [abs_of_neg ha.2]
    have h := (cone (z := UG) (by simp [U,min_le_iff])).1
    linarith only [h,hUG.2]
  have hv : |w| ≤ 1 := by
    rw [abs_of_neg (hw.2.trans_lt hb)]
    rw [abs_of_neg ha.2] at hx
    linarith only [hal,hw.1,hx]
  have hV : |coordV n w| ≤ 1 := by
    change |- |w|^(1/(2*(n:ℝ)))| ≤ 1
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg w) _)]
    exact Real.rpow_le_one (abs_nonneg _) hv (by positivity)
  have common (s : ℝ) (h : s ≤ |a|^(-1-η) + |a|^(-2-η)) :
      C*(ε*s + ε*|coordV n w| *|a|^(-10:ℝ)) ≤ P*ε := calc
    _ ≤ L*ε := by
      have hh := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg a) (-10:ℝ)) hV) he.1.le
      dsimp only [L]
      calc
        _ ≤ C*(ε*(|a|^(-1-η)+|a|^(-2-η))+ε*|a|^(-10:ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h he.1.le)
            (by linarith only [hh])) hC.le
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hg) he.1.le
  exact ⟨hr.trans_eq (by dsimp [K]; ring),h₁.trans (common _ (le_add_of_nonneg_right
    (Real.rpow_nonneg (abs_nonneg _) _))),h₂.trans (common _ (le_add_of_nonneg_left
    (Real.rpow_nonneg (abs_nonneg _) _)))⟩

end CriticalCollapse.Cond
