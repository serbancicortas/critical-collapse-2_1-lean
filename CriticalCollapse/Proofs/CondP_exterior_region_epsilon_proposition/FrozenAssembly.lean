module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.CorrectedStatement
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.FrozenIncomingSize
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.FrozenComparisonSizes
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.BondiFromFirstOrder
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.ComparisonChart
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.IncomingAssembly
public import CriticalCollapse.Proofs.BdSmall2.BdSmall
import CriticalCollapse.Proofs.Eps290.Approximate

@[expose] public section
namespace CriticalCollapse.Cond
open Set B0 B0x287 DoubleNull Elem Geom NCData P66ExtA Rrx294

private def frozenWeightedAt (C c : ℝ) (PT : Set (ℝ × ℝ))
    (Ω2Tε rTε φTε : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  let lΩTε : ℝ × ℝ → ℝ := fun q => Real.log (Ω2Tε q)
  |rTε p - -p.1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
  |partialU PT rTε p + 1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
  C⁻¹ * |p.1| ^ (c ^ 2 + 2) ≤ partialV PT rTε p ∧
  partialV PT rTε p ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
  |rTε p| ≤ C * |p.1| ∧
  |partialV PT rTε p| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
  |partialV PT (partialV PT rTε) p| ≤ C * |p.1| ^ (2 * (c ^ 2 + 1) + 1) ∧
  |partialV PT (partialV PT (partialV PT rTε)) p| ≤
    C * |p.1| ^ (3 * (c ^ 2 + 1) + 1) ∧
  |partialV PT (partialV PT (partialV PT (partialV PT rTε))) p| ≤
    C * |p.1| ^ (4 * (c ^ 2 + 1) + 1) ∧
  C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2Tε p ∧ Ω2Tε p ≤ C * |p.1| ^ (c ^ 2) ∧
  |partialV PT lΩTε p| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
  |partialV PT (partialV PT lΩTε) p| ≤ C * |p.1| ^ (2 * (c ^ 2 + 1)) ∧
  |partialV PT (partialV PT (partialV PT lΩTε)) p| ≤
    C * |p.1| ^ (3 * (c ^ 2 + 1)) ∧
  |partialV PT φTε p| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
  |partialV PT (partialV PT φTε) p| ≤ C * |p.1| ^ (2 * (c ^ 2 + 1)) ∧
  |partialV PT (partialV PT (partialV PT φTε)) p| ≤
    C * |p.1| ^ (3 * (c ^ 2 + 1)) ∧
  |partialU PT φTε p| ≤ C * |p.1| ^ (-1 : ℝ)

private theorem frozenWeighted_mono {C M c : ℝ} {PT : Set (ℝ × ℝ)}
    {O r f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hC : 0 < C) (cM : C ≤ M)
    (h : frozenWeightedAt C c PT O r f p) : frozenWeightedAt M c PT O r f p := by
  have grow {z y : ℝ} (h : z ≤ C*y) (hy : 0 ≤ y) := h.trans (mul_le_mul_of_nonneg_right cM hy)
  have lower {z y : ℝ} (h : C⁻¹*y ≤ z) (hy : 0 ≤ y) := (mul_le_mul_of_nonneg_right (inv_anti₀ hC cM) hy).trans h
  obtain ⟨r0,rU,rVl,rVh,r,r1,r2,r3,r4,Ol,Oh,l1,l2,l3,f1,f2,f3,fU⟩ := h
  exact ⟨grow r0 (by positivity),grow rU (by positivity),lower rVl (by positivity),
    grow rVh (by positivity),grow r (by positivity),grow r1 (by positivity),grow r2 (by positivity),
    grow r3 (by positivity),grow r4 (by positivity),lower Ol (by positivity),grow Oh (by positivity),
    grow l1 (by positivity),grow l2 (by positivity),grow l3 (by positivity),
    grow f1 (by positivity),grow f2 (by positivity),grow f3 (by positivity),grow fU (by positivity)⟩

private def frozenBondiAt (C : ℝ) (PT : Set (ℝ × ℝ))
    (Ω2Tε rTε φTε : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  let γTε := lapseGamma PT Ω2Tε rTε
  let γBarTε := lapseGammaBar PT rTε
  C⁻¹ * |p.1| ^ (-2 : ℝ) ≤ γTε p ∧ γTε p ≤ C * |p.1| ^ (-2 : ℝ) ∧
  |bondiDr1 PT rTε γTε p| ≤ C * |p.1| ^ (-3 : ℝ) ∧
  |bondiDr2 PT rTε γTε p| ≤ C * |p.1| ^ (-4 : ℝ) ∧
  |bondiDr3 PT rTε γTε p| ≤ C * |p.1| ^ (-5 : ℝ) ∧
  |γBarTε p| ≤ C ∧
  |bondiDr1 PT rTε γBarTε p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
  |bondiDr2 PT rTε γBarTε p| ≤ C * |p.1| ^ (-2 : ℝ) ∧
  |bondiDr3 PT rTε γBarTε p| ≤ C * |p.1| ^ (-3 : ℝ) ∧
  |bondiDr1 PT rTε φTε p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
  |bondiDr2 PT rTε φTε p| ≤ C * |p.1| ^ (-2 : ℝ) ∧
  |bondiDr3 PT rTε φTε p| ≤ C * |p.1| ^ (-3 : ℝ) ∧
  |partialU PT φTε p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
  |bondiDr1 PT rTε (partialU PT φTε) p| ≤ C * |p.1| ^ (-2 : ℝ) ∧
  |bondiDr2 PT rTε (partialU PT φTε) p| ≤ C * |p.1| ^ (-3 : ℝ) ∧
  |bondiDr3 PT rTε (partialU PT φTε) p| ≤ C * |p.1| ^ (-4 : ℝ)

private theorem frozenBondi_mono {C M : ℝ} {PT : Set (ℝ × ℝ)}
    {O r f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hC : 0 < C) (cM : C ≤ M)
    (h : frozenBondiAt C PT O r f p) : frozenBondiAt M PT O r f p := by
  have grow {z y : ℝ} (h : z ≤ C*y) (hy : 0 ≤ y) := h.trans (mul_le_mul_of_nonneg_right cM hy)
  have lower {z y : ℝ} (h : C⁻¹*y ≤ z) (hy : 0 ≤ y) := (mul_le_mul_of_nonneg_right (inv_anti₀ hC cM) hy).trans h
  obtain ⟨lo,hi,g1,g2,g3,b0,b1,b2,b3,f1,f2,f3,n0,n1,n2,n3⟩ := h
  exact ⟨lower lo (by positivity),grow hi (by positivity),grow g1 (by positivity),
    grow g2 (by positivity),grow g3 (by positivity),b0.trans cM,grow b1 (by positivity),
    grow b2 (by positivity),grow b3 (by positivity),grow f1 (by positivity),grow f2 (by positivity),
    grow f3 (by positivity),grow n0 (by positivity),grow n1 (by positivity),
    grow n2 (by positivity),grow n3 (by positivity)⟩

theorem exteriorFrozen_assemble
    (hBoot : Skel.P_exterior_region_epsilon_proposition_difference_bootstrap_ext)
    (hC1 : Skel.P_exterior_region_epsilon_proposition_c1_differences_exterior)
    (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c^2 = (2*(n:ℝ)-1)/(2*n)) (Λ : ℝ) (hΛ : Λ < 0) :
    CorrectedExteriorRegionEpsilonConclusion n hn c hc hcn Λ hΛ := by
  have eqc : c = b0c n := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hcn.trans (b0c_sq_eq n hn).symm) with h|h
    · exact h
    · linarith only [hc,h,b0Par_c_pos n hn]
  subst c
  let c := b0c n
  let q := c^2
  let α := b0alpha n
  let κ := kappaLN n c Λ
  have hκ : 0 < κ := by
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛ' := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]; positivity
  have gap : 0 < 2-α := (b0Par_two_sub_alpha n hn).2.1
  have lo : 7/8 ≤ q := (b0Par_c_sq_mem n hn).1.1
  have hq : 0 ≤ q := sq_nonneg _
  have q1 : q ≤ 1 := (b0Par_c_sq_mem n hn).1.2.le
  intro B hB
  obtain ⟨m,hm,source⟩ := exteriorFrozen_attained_incoming_and_full_edge n hn c hc hcn Λ hΛ B hB
  let m₀ := min m (min ((2-α)/4) (1/4))
  refine ⟨m₀,lt_min hm (lt_min (by positivity) (by norm_num)),?_⟩
  intro η hη
  have ηm := hη.2.trans_le (min_le_left _ _)
  have ηg : η ≤ (2-α)/4 := hη.2.le.trans (by simp [m₀,min_le_iff])
  have η4 : η ≤ 1/4 := hη.2.le.trans (by simp [m₀,min_le_iff])
  obtain ⟨Ux,Vx,C,hUx,hVx,hC,D,hDω,J,K,hD,hω,hJ,_,run⟩ := source η ⟨hη.1,ηm⟩
  let A := max C (max B (4/κ))
  let CS := max 4 (max A (|Λ| * A * (3/8)))
  have cA : C ≤ A := le_max_left _ _
  have bA : B ≤ A := le_max_of_le_right (le_max_left _ _)
  have κA : 4/κ ≤ A := le_max_of_le_right (le_max_right _ _)
  have hA := hC.trans_le cA
  have s1 : 1 ≤ CS := (by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _)
  have hCS := zero_lt_one.trans_le s1
  let CJ := 128*(max CS (max (4/κ) 1))^2
  have jpos : 0 < CJ := by
    have hh : 0 < max CS (max (4/κ) 1) := hCS.trans_le (le_max_left _ _)
    dsimp [CJ]; positivity
  obtain ⟨Us,hus,small⟩ := exteriorComparison_smallRadius hA hq
  obtain ⟨Up,hUp,pow⟩ := finite_power_threshold (fun _ : Unit => B)
    (fun _ => 2-α) (fun _ => (1/2:ℝ)) (fun _ => gap) (by norm_num)
  obtain ⟨Ud,hUd,dom⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  obtain ⟨Ug,hUg,geo⟩ := exteriorCorrectedSeam_in_fullCone n hn hc hΛ
  obtain ⟨Uc,CB,CC,hUc,hCB,hCC,boot⟩ := exteriorComparison_bootstrapC1_from_edge hBoot hC1
    n hn Λ hΛ η CS CS D hDω J 1 ⟨hη.1,ηg⟩ s1 s1 hD hω hJ one_pos
  obtain ⟨CF,hCF,bond⟩ := exteriorComparison_bondi_of_firstOrder (α := α) hCS hCB.le hCC hq
    (by linarith only [gap]) ⟨hη.1.le,by linarith only [η4]⟩ (by linarith only [η4,lo]) hΛ.le
  let M := max C (max CC CF)
  have cM : C ≤ M := le_max_left _ _
  have hM := hC.trans_le cM
  let U := min Ux (min Us (min Up (min Ud (min Ug Uc))))
  let Vstar := min Vx (min 1 CJ⁻¹)
  refine ⟨U,Vstar,M,lt_min hUx (lt_min hus.1 (lt_min hUp.1 (lt_min hUd (lt_min hUg hUc.1)))),
    lt_min hVx (lt_min one_pos (inv_pos.mpr jpos)),hM,?_⟩
  intro a ha V₀ hV Op rp fp OV rV fV bg
  have cone {Z : ℝ} (hz : U ≤ Z) : a ∈ Ico (-Z) 0 := ⟨(neg_le_neg hz).trans ha.1,ha.2⟩
  have vCut : V₀ ∈ Ioc 0 (min 1 CJ⁻¹) := ⟨hV.1,hV.2.trans (min_le_right _ _)⟩
  obtain ⟨W₀,hW₀,e₀,Ci,he₀,hCi,solve⟩ := run a (cone (min_le_left _ _)) V₀
    ⟨hV.1,hV.2.trans (min_le_left _ _)⟩ Op rp fp OV rV fV bg
  obtain ⟨eg,heg,order⟩ := geo a (cone (by simp [U,min_le_iff]))
  obtain ⟨ep,hep,_,absorb⟩ := BdSmall2.bdSmall_existsCutoff hη.1 (le_refl (1:ℝ))
  let DB := b0P n a V₀
  let E := regionExt a V₀
  let PB := regionIIV n c Λ a ∪ E
  let O := fun p : ℝ × ℝ => if p.2 < 0 then 2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1)*Op (p.1,-|p.2|^(2*(n:ℝ))) else OV p
  let r := fun p : ℝ × ℝ => if p.2 < 0 then rp (p.1,-|p.2|^(2*(n:ℝ))) else rV p
  let f := fun p : ℝ × ℝ => if p.2 < 0 then fp (p.1,-|p.2|^(2*(n:ℝ))) else fV p
  obtain ⟨shape,phys,eO,er,ef,center,bpos⟩ := exteriorBackground_fullLift hn hΛ ha.2 hV.1 bg
    (dom c hcn a (cone (by simp [U,min_le_iff])))
  rw [shape] at phys bpos
  change IsDoubleNullSolution 3 Λ DB O r f at phys
  change ∀ p ∈ DB, 0 < partialV DB r p at bpos
  change EqOn O OV PB at eO
  change EqOn r rV PB at er
  change EqOn f fV PB at ef
  have ue : UniqueDiffOn ℝ E := CovRootA.uniqueDiffOn_regionExt hV.1
  have sub : E ⊆ DB := fun p hp => ⟨hp.1,hp.2.1,(b0Vchart_neg hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have epb : E ⊆ PB := subset_union_right
  have se := Model2.isDoubleNullSolution_mono phys sub ue
  have sb : IsDoubleNullSolution 3 Λ PB OV rV fV := bg.2.2.2.1
  have posB (p) (hp : p ∈ PB) : 0 < partialV PB rV p := (bg.2.2.2.2.2.2.1 p hp).2
  have raw := exteriorFinite_exteriorRows hV.1 bg (eO.mono subset_union_right) (er.mono subset_union_right) (ef.mono subset_union_right)
  have ab {Z : ℝ} (hz : U ≤ Z) {p : ℝ × ℝ} (hp : p ∈ E) : |p.1| ≤ Z := by
    rw [abs_of_neg hp.2.1]; exact (neg_le_neg hp.1).trans (neg_le.mp (cone hz).1)
  have smallP {p : ℝ × ℝ} (hp : p ∈ E) := small |p.1| ⟨abs_pos.mpr hp.2.1.ne,ab (by simp [U,min_le_iff]) hp⟩
  have slope {p : ℝ × ℝ} (hp : p ∈ E) : κ/4*|p.1|^(q+2) ≤ partialV E r p := by
    let y := κ/2*|p.1|^(q+2)
    have hy : 0 < y := mul_pos (half_pos hκ) (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)
    have err := (raw p hp).2.2.2.2.2.2.2.2.1
    change |partialV E r p-y| ≤ B*(|y| * |p.1|^(2-α)) at err
    rw [abs_of_pos hy,mul_left_comm] at err
    have hh := mul_le_mul_of_nonneg_left (pow |p.1| ⟨abs_nonneg _,ab (by simp [U,min_le_iff]) hp⟩ ()) hy.le
    dsimp only [y] at err hh
    linarith only [(abs_le.mp err).1,hh]
  have minSlope {p : ℝ × ℝ} (hp : p ∈ E) : A⁻¹*|p.1|^(q+2) ≤ partialV E r p := by
    have coeff : A⁻¹ ≤ κ/4 := by simpa only [inv_div] using inv_anti₀ (div_pos (by norm_num : (0:ℝ)<4) hκ) κA
    exact (mul_le_mul_of_nonneg_right coeff (by positivity)).trans (slope hp)
  have sz p (hp : p ∈ E) : exteriorComparisonSizeRows q CS E O r f p :=
    exteriorComparison_backgroundSize hV.1 hB bA bg (eO.mono epb) (er.mono epb) (ef.mono epb) se hp (smallP hp) (minSlope hp)
  have szB p (hp : p ∈ E) : exteriorComparisonSizeRows q CS PB OV rV fV p := by
    apply exteriorComparison_sizeRows_on_ambient sb epb ue hp
    apply exteriorComparison_backgroundSize hV.1 hB bA bg (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (Model2.isDoubleNullSolution_mono sb epb ue) hp (smallP hp)
    rw [← partialV_congr (er.mono epb) hp]; exact minSlope hp
  let κ₁ := min 1 (κ/(2*CS))*(4:ℝ)^(-(q+2))
  let Y := min (κ₁*V₀/2) V₀
  have Ypos : 0 < Y := by
    have kpos := lt_min one_pos (div_pos hκ (mul_pos two_pos hCS))
    dsimp [Y,κ₁]; exact lt_min (half_pos (mul_pos (mul_pos kpos (Real.rpow_pos_of_pos (by norm_num) _)) hV.1)) hV.1
  let W := min (min W₀ Y) (V₀/2)
  have wp := lt_min (lt_min hW₀.1 Ypos) (half_pos hV.1)
  have wv : W < V₀ := (min_le_right _ _).trans_lt (half_lt_self hV.1)
  have wy : W ≤ Y := min_le_of_left_le (min_le_right _ _)
  have wa : -1 ≤ a := (neg_le_neg hus.2).trans (cone (Z := Us) (by simp [U,min_le_iff])).1
  have hL : coordV n (vCurve c Λ a) < 0 := b0Vchart_neg (Riixi300.xi_vCurve_neg_of_neg hc.ne' hΛ ha.2)
  obtain ⟨ei,hei,I,hI,inc⟩ := exteriorIncoming_from_frozenComparisons (α := α) (loss := 2*η)
    (by omega : 1 ≤ n) ha.2 wa hL wp wv hM (by linarith only [η4]) (by linarith only [ηg,gap]) sb posB
  let e := min e₀ (min eg (min ep ei))
  refine ⟨W,⟨wp,wv.le⟩,e,max Ci I,lt_min he₀ (lt_min heg (lt_min hep hei)),hCi.trans_le (le_max_left _ _),?_⟩
  intro ε he b ce α' N ne s S Dbg Pbg DbgV Pfull rfull ffull Ofull RI S₁ D₁ G S₁V T TL Wmax S₂V S₂ Ext PT Q
  have cut {Z : ℝ} (hz : e ≤ Z) : ε ∈ Ioo 0 Z := ⟨he.1,he.2.trans_le hz⟩
  obtain ⟨hb,hs,he1⟩ := order ε (cut (by simp [e,min_le_iff]))
  change b ∈ Ioo a 0 at hb
  change S ∈ Ioo (b0VGamma n b) 0 at hs
  have be : uEps ε = b := rfl
  have decay : |b|^η ≤ ε := by simpa only [one_mul,be] using absorb ε he.1 ((cut (Z := ep) (by simp [e,min_le_iff])).2.le)
  obtain ⟨O₁,R₁,F₁,Ov,Rv,Fv,Ot,rt,ft,hab,width,sol,cent,top,positive,power,pair,full,pos,seam,term,weighted,bd,inSize,edges,_⟩ := solve ε (cut (min_le_left _ _))
  change IsDoubleNullSolution 3 Λ PT Ot rt ft at full
  have qsub : Q ⊆ PT := fun p hp => Or.inr ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans ((min_le_of_left_le (min_le_left _ _) : W ≤ W₀).trans width)⟩
  let old := Icc S V₀
  let χ := tildeV ε q |b| (fun v => O (b,v)/derivWithin (fun z => r (b,z)) old v)
  have fullEq : Pfull = DB := shape
  have chart := exteriorComparison_chartBounds (c := c) hV.1 hs.2 ⟨he.1,he1⟩ q1 s1 hκ
      ⟨hb.1.le,hb.2⟩ hs.1.le (vCut.2.trans (min_le_right _ _)) phys
      (fun v hv => bpos _ ⟨hb.1.le,hb.2,hs.1.le.trans hv.1,hv.2⟩) (by
    intro v hv p L
    have hp : p ∈ E := ⟨hb.1.le,hb.2,hv⟩
    have aS := exteriorComparison_sizeRows_on_ambient phys sub ue hp (sz p hp)
    obtain ⟨_,_,_,_,_,rv,ol,oh,_,jl,jr,_⟩ := aS
    have dx := Model2.partialV_subset sub ue hp (phys.2.2.2.1.differentiableOn (by decide) _ (sub hp))
    refine ⟨ol,oh,dx ▸ slope hp,rv,jr 2 (by decide),jr 3 (by decide),?_,?_⟩
    · simpa only [Function.iterate_one,Nat.cast_one,one_mul] using (jl 1 (by decide)).2
    · exact (jl 2 (by decide)).2)
  obtain ⟨eqChart,yv,ywidth,χ1,v0,vm,vright,vj⟩ := chart
  have eqT : EqOn T χ old := by
    change EqOn (tildeVMap Pfull c b ε O r) χ old
    rw [fullEq]; exact eqChart
  have eqW : Wmax = χ V₀ := eqT ⟨hs.2.le.trans hV.1.le,le_rfl⟩
  let Rχ := kR a b 0 (χ V₀)
  have ex (p : ℝ × ℝ) (hp : p ∈ Rχ) : p ∈ Ext := ⟨hp.1.1,hp.1.2,hp.2.1,eqW.symm ▸ hp.2.2⟩
  have sx p (hp : p ∈ Rχ) : exteriorComparisonSizeRows q CS PT Ot rt ft p := by
    apply exteriorComparison_perturbedSize hC cA full (Or.inr (ex p hp)) (hp.1.2.trans_lt hb.2)
      (small _ ⟨abs_pos.mpr (hp.1.2.trans_lt hb.2).ne,by
        rw [abs_of_neg (hp.1.2.trans_lt hb.2)]
        exact (neg_le_neg hp.1.1).trans (neg_le.mp (cone (Z := Us) (by simp [U,min_le_iff])).1)⟩)
    exact weighted p (ex p hp)
  have trace (v : ℝ) (hv : v ∈ Icc 0 V₀) :
      rt (b,χ v) = r (b,v) ∧ ft (b,χ v) = (1-ε)*f (b,v) ∧ Ot (b,χ v) = |b|^(-(ε*q*(2-ε)))*O (b,v) := by
    have hv' : v ∈ old := ⟨hs.2.le.trans hv.1,hv.2⟩
    rw [← eqT hv']; exact term v hv'
  have sEq : b0Vchart n (vCurveEps (b0c n) Λ ε b) = S := by
    change b0Vchart n _ = b0Vchart n (vCurve ((1-ε)*c) Λ b)
    rw [Eps290.vCurveEps_eq_vCurve]; rfl
  have firstA := boot a (cone (by simp [U,min_le_iff])) V₀ vCut O r f phys center
  have eshape : E = Ico a (0:ℝ) ×ˢ Icc 0 V₀ := by
    ext p; exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [← eshape] at firstA
  have first := firstA se sz ε ⟨he.1,he1⟩
  dsimp only at first
  simp only [be,sEq] at first
  have p0 (u : ℝ) (hu : u ∈ Icc a b) : (u,0) ∈ PB := Or.inr ⟨hu.1,hu.2.trans_lt hb.2,le_rfl,hV.1.le⟩
  have edg (u : ℝ) (hu : u ∈ Icc a b) := edges u hu
  change ∀ u ∈ Icc a b, |Gt36.bondiGammabar PT rt (u,0)-Gt36.bondiGammabar Pfull r (u,0)| ≤ D*ε*|u|^(2-η) ∧
    |partialU PT ft (u,0)-(1-ε)*partialU Pfull f (u,0)| ≤ D*ε*|u|^(1-α-η) ∧
    |Real.log (Ot (u,0))-Real.log (OV (u,0))| ≤ hDω*ε*(1+Real.log (1/|u|)) ∧ _ at edg
  rw [fullEq] at edg
  obtain ⟨bootRows,c1Rows⟩ := first hb.1 (by simpa only [one_mul] using decay) yv ywidth χ1 v0 vm (fun w hw => (vj w hw).1)
    PT Ot rt ft (fun p hp => Or.inr (ex p hp)) full sx trace vright
    (fun u hu => ⟨(edg u hu).1,(edg u hu).2.1⟩) (fun u hu => by rw [eO (p0 u hu)]; exact (edg u hu).2.2)
  let box := kR a b 0 W
  have inY {p} (hp : p ∈ box) : p ∈ kR a b 0 Y := ⟨hp.1,hp.2.1,hp.2.2.trans wy⟩
  have yw : 2*Y ≤ χ V₀ := ywidth
  have inX {p} (hp : p ∈ box) : p ∈ Rχ := ⟨hp.1,hp.2.1,hp.2.2.trans (wy.trans (by linarith only [Ypos,yw]))⟩
  have inE {p} (hp : p ∈ box) : p ∈ E := ⟨hp.1.1,hp.1.2.trans_lt hb.2,hp.2.1,hp.2.2.trans wv.le⟩
  have ebR := er.mono epb
  have ebF := ef.mono epb
  have rU {p} (hp : p ∈ E) := (partialU_congr ebR hp).trans
    (Model2.partialU_subset epb ue hp (sb.2.2.2.1.differentiableOn (by decide) _ (epb hp)))
  have fU {p} (hp : p ∈ E) := (partialU_congr ebF hp).trans
    (Model2.partialU_subset epb ue hp (sb.2.2.2.2.1.differentiableOn (by decide) _ (epb hp)))
  have rY {p} (hp : p ∈ E) := (partialV_congr ebR hp).trans
    (Model2.partialV_subset epb ue hp (sb.2.2.2.1.differentiableOn (by decide) _ (epb hp)))
  have fY {p} (hp : p ∈ E) := (partialV_congr ebF hp).trans
    (Model2.partialV_subset epb ue hp (sb.2.2.2.2.1.differentiableOn (by decide) _ (epb hp)))
  have crows (loss : ℝ) (hl : loss = η ∨ loss = 2*η) (p) (hp : p ∈ box) := by
    have h := c1Rows loss hl p (inY hp)
    rw [ebR (inE hp),rU (inE hp),fU (inE hp),fY (inE hp)] at h
    exact h
  have brows (p) (hp : p ∈ box) := by
    have h := bootRows p (inY hp)
    rw [fY (inE hp),fU (inE hp),eO (epb (inE hp)),rY (inE hp)] at h
    exact h
  have W1 := wv.le.trans (vCut.2.trans (min_le_left _ _))
  have boxT : box ⊆ PT := fun p hp => Or.inr (ex p (inX hp))
  have boxB : box ⊆ PB := fun _ hp => epb (inE hp)
  have rest := bond hb.1 hb.2 wa ⟨wp,W1⟩ ⟨he.1.le,he1.le⟩ decay
    boxB boxT
    sb full posB (fun p hp => (pos p hp).2)
    (fun p hp => szB p (inE hp)) (fun p hp => sx p (inX hp))
    (crows η (Or.inl rfl)) brows (2*η) (Or.inr rfl)
  have cMax : CC ≤ M := le_max_of_le_right (le_max_left _ _)
  have fMax : CF ≤ M := le_max_of_le_right (le_max_right _ _)
  have useC {v t : ℝ} (h : v ≤ CC*ε*t) (ht : 0 ≤ t) : v ≤ M*(ε*t) := by
    rw [mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right cMax (mul_nonneg he.1.le ht))
  have useF {v t : ℝ} (h : v ≤ CF*(ε*t)) (ht : 0 ≤ t) : v ≤ M*(ε*t) :=
    h.trans (mul_le_mul_of_nonneg_right fMax (mul_nonneg he.1.le ht))
  have combined p (hp : p ∈ box) :
    let γTε := lapseGamma PT Ot rt
    let γV_bg := lapseGamma PB OV rV
    let γBarTε := lapseGammaBar PT rt
    let γBarV_bg := lapseGammaBar PB rV
    |rt p - rV p| ≤ M * (ε * |p.1| ^ (c ^ 2 + 2 - 2 * η)) ∧
    |partialU PT rt p - partialU PB rV p| ≤
      M * (ε * (|p.1| ^ (2 - 2 * η) + p.2 * |p.1| ^ (c ^ 2 + 1 - 2 * η))) ∧
    |partialU PT ft p - (1 - ε) * partialU PB fV p| ≤
      M * (ε * |p.1| ^ (1 - α - 2 * η)) ∧
    |partialV PT ft p - (1 - ε) * partialV PB fV p| ≤
      M * (ε * |p.1| ^ (c ^ 2 + 1 - 2 * η)) ∧
    |γTε p - γV_bg p| ≤ M * (ε * |p.1| ^ (-2 - 2 * η)) ∧
    |bondiDr1 PT rt γTε p - bondiDr1 PB rV γV_bg p| ≤
      M * (ε * |p.1| ^ (-3 - 2 * η)) ∧
    |bondiDr2 PT rt γTε p - bondiDr2 PB rV γV_bg p| ≤
      M * (ε * |p.1| ^ (-4 - 2 * η)) ∧
    |γBarTε p - γBarV_bg p| ≤
      M * (ε * (|p.1| ^ (2 - 2 * η) + p.2 * |p.1| ^ (c ^ 2 + 1 - 2 * η))) ∧
    |bondiDr1 PT rt γBarTε p - bondiDr1 PB rV γBarV_bg p| ≤
      M * (ε * |p.1| ^ (-1 - 2 * η)) ∧
    |bondiDr2 PT rt γBarTε p - bondiDr2 PB rV γBarV_bg p| ≤
      M * (ε * |p.1| ^ (-2 - 2 * η)) ∧
    |bondiDr1 PT rt ft p - (1 - ε) * bondiDr1 PB rV fV p| ≤
      M * (ε * |p.1| ^ (-1 - 2 * η)) ∧
    |bondiDr2 PT rt ft p - (1 - ε) * bondiDr2 PB rV fV p| ≤
      M * (ε * |p.1| ^ (-2 - 2 * η)) ∧
    |partialU PT ft p - (1 - ε) * partialU PB fV p| ≤
      M * (ε * |p.1| ^ (1 - α - 2 * η)) ∧
    |bondiDr1 PT rt (partialU PT ft) p -
      (1 - ε) * bondiDr1 PB rV (partialU PB fV) p| ≤
      M * (ε * |p.1| ^ (-2 - 2 * η)) := by
    obtain ⟨r₀,u₀,d₀,v₀⟩ := crows (2*η) (Or.inr rfl) p hp
    obtain ⟨g,g₁,g₂,gb,gb₁,gb₂,f₁,f₂,n₀,n₁⟩ := rest p hp
    have w0 : 0 ≤ p.2 := hp.2.1
    exact ⟨useC r₀ (by positivity),useC u₀ (by positivity),useC d₀ (by positivity),
      useC v₀ (by positivity),useF g (by positivity),useF g₁ (by positivity),useF g₂ (by positivity),
      useF gb (by positivity),useF gb₁ (by positivity),useF gb₂ (by positivity),useF f₁ (by positivity),
      useF f₂ (by positivity),useF n₀ (by positivity),useF n₁ (by positivity)⟩
  have t0 : T 0 = 0 := intervalIntegral.integral_same
  have term₀ := term 0 ⟨hs.2.le,hV.1.le⟩
  change rt (b,T 0) = r (b,0) ∧ ft (b,T 0) = (1-ε)*f (b,0) ∧ _ at term₀
  rw [t0,er (p0 b ⟨hb.1.le,le_rfl⟩),ef (p0 b ⟨hb.1.le,le_rfl⟩)] at term₀
  obtain ⟨images,paired⟩ := inc ε (cut (by simp [e,min_le_iff])) b ⟨hb.1.le,hb.2⟩ PT rt ft
    (fun p hp => qsub ⟨hp.1.1,hp.1.2,hp.2⟩)
    (full.2.2.2.1.differentiableOn (by decide)) (full.2.2.2.2.1.differentiableOn (by decide)) term₀.1 term₀.2.1
    (fun p hp => by
      obtain ⟨hr,hu,hfu,hfv,_,_,_,_,_,_,hf₁,hf₂,_⟩ := combined p hp
      exact ⟨hr,hu,hfu,hfv,hf₁,hf₂⟩)
  refine ⟨O₁,R₁,F₁,Ov,Rv,Fv,Ot,rt,ft,hab,(min_le_of_left_le (min_le_left _ _) : W ≤ W₀).trans width,
    sol,cent,top,positive,power,pair,full,pos,seam,term,?_,?_,?_,?_,images,?_⟩
  · exact fun p hp => frozenWeighted_mono hC cM (weighted p hp)
  · exact fun p hp => frozenBondi_mono hC cM (bd p hp)
  · intro v hv
    obtain ⟨a₁,a₂,a₃,a₄⟩ := inSize v hv
    exact ⟨a₁.trans (le_max_left _ _),a₂.trans (le_max_left _ _),a₃.trans (le_max_left _ _),a₄.trans (le_max_left _ _)⟩
  · exact fun p hp => combined p ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩
  · intro w v hw hv heq
    obtain ⟨h₀,h₁,h₂⟩ := paired w v hw hv heq
    have g := mul_le_mul_of_nonneg_right (le_max_right Ci I) he.1.le
    exact ⟨h₀.trans g,h₁.trans g,h₂.trans g⟩

end CriticalCollapse.Cond
