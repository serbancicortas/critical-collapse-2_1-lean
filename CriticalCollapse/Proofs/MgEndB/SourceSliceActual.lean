module

public import CriticalCollapse.Proofs.MgEndB.SourceActual
public import CriticalCollapse.Proofs.MgEndB.SourceSlice
public import CriticalCollapse.Proofs.Mgi284.H2Hardy

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory Mg155 Cont180 Mgd230 Mgv242 Mgp282 Mgh1290 Mgh1o297 Mgh2292

/-- MG-PSI-SOURCE#sharp, H4MG-CLOSE L192–202: the actual source
integral on every radial subinterval, from the full-slice H1–H3 inputs.
The coefficient c4 is derived at the supplied constants. -/
theorem psi_source_slice {k : ℕ} {Λ R Rmax a ρ₀ t ε b A At E S : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (ha2 : a ≤ 2*ρ₀) (ht : t ∈ Ico 0 a)
    (hA : 0 ≤ A) (hAt : 0 ≤ At) (hE : 0 ≤ E)
    (hε : 0 < ε) (hεb : ε ≤ b) (hbB : b ≤ r (t,a)) (hBR : r (t,a) ≤ Rmax)
    (hpt1 : ∀ y ∈ Ioc 0 (r (t,a)), |y*bondiX D r φ a (uB D r t,y)| ≤ A)
    (hptw : ∀ y ∈ Ioc 0 (r (t,a)),
      |bondiX D r φ a (uB D r t,y)| ≤ (A+At)*y^(-1+(1/100:ℝ)/2))
    (henergy : (∫ y in (0:ℝ)..r (t,a),
      y*partialV (bondiImage D r a) (bondiW D r φ a) (uB D r t,y)^2) ≤ E^2)
    (hxi : (∫ y in (0:ℝ)..r (t,a),
      (bondiW D r φ a (uB D r t,y)-bondiGamBar D r a (uB D r t,y)*bondiX D r φ a (uB D r t,y))^2/y) ≤ E^2)
    (hsecond : (∫ y in (0:ℝ)..r (t,a),
      y*partialV (bondiImage D r a) (bondiX D r φ a) (uB D r t,y)^2) ≤ S) :
    let ρ : ℝ := 1/100
    let δ := 1-Elem.dataMass Λ R d ρ₀
    let c4 := |Λ| * (4*(A+At)/(δ*Real.sqrt ρ))*E/2
    let U := bondiImage D r a
    let X := bondiX D r φ a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let ps := psi U w
    (∫ y in ε..b, y^(1-ρ)*sourceG U gb X (uB D r t,y)^2) ≤
      psiSourceConstant Λ δ ρ A At E S 1 Rmax +
      60*c4^2*(∫ y in ε..b, y^5*partialV U ps (uB D r t,y)^2) +
      240*c4^2*(∫ y in ε..b, y^3*ps (uB D r t,y)^2) := by
  intro ρ δ c4 U X w gb ps
  have ha : 0 < a := ht.1.trans_lt ht.2
  let s := uB D r t
  let B := r (t,a)
  have hB0 : 0 ≤ B := (hε.le.trans hεb).trans hbB
  have hsub : Icc ε b ⊆ Icc 0 B := Icc_subset_Icc hε.le hbB
  have hmap : MapsTo (fun y:ℝ => (s,y)) (Icc 0 B) U := by
    intro y hy
    obtain ⟨v,_,hp,he⟩ := section_mem hΛ hd hDp hv ⟨le_rfl,ha⟩ ht hy
    exact ⟨(t,v),hp,he⟩
  have hmapOff : MapsTo (fun y:ℝ => (s,y)) (Icc ε b)
      (BondiS210.bondiImage D r (deltaP a \ centerLine)) := by
    intro y hy
    exact cutoffBondi_subset_sdiff hd hDp hv ht.1 ht.2 hε
      ⟨t,⟨ht.1,le_rfl⟩,rfl,⟨hy.1,hy.2.trans hbB⟩⟩
  have hreg := bondiG_sdiff_fields hΛ hd hDp hv hf ha
  have hG := hreg.2.2.2.comp (continuousOn_const.prodMk continuousOn_id) hmapOff
  have hps := hreg.2.1.comp (continuousOn_const.prodMk continuousOn_id) hmapOff
  have hgp := hreg.2.2.1.comp (continuousOn_const.prodMk continuousOn_id) hmapOff
  have hj := fullBondi_w_X_C1 hΛ hd ha hDp hv
  have hparts := fullBondi_partials_continuousOn hΛ hd ha hDp hv
  have hwr := hparts.2.1.comp (continuousOn_const.prodMk continuousOn_id) hmap
  have hXr := hparts.2.2.2.1.comp (continuousOn_const.prodMk continuousOn_id) hmap
  have hxc := (hj.1.continuousOn.sub ((fullBondi_gb_C2 hΛ hd ha hDp hv).continuousOn.mul
    hj.2.continuousOn)).comp (continuousOn_const.prodMk continuousOn_id) hmap
  have hiwr := (continuousOn_id.mul (hwr.pow 2)).intervalIntegrable_of_Icc (μ := volume) hB0
  have hiXr := (continuousOn_id.mul (hXr.pow 2)).intervalIntegrable_of_Icc (μ := volume) hB0
  have hixi := (Mgi284.mgH2_hardy_slice hΛ hd ha hDp hv ht ⟨hB0,le_rfl⟩).1
  have hpt := psi_source_pointwise hΛ hd hf hρ₀ hm hDp hv ha2 ht hA hAt hE hpt1 hptw henergy
  have hh := source_slice_integral hε hεb hbB hBR (ρ := ρ) (by norm_num [ρ])
    hG (hwr.mono hsub) (hXr.mono hsub) (hxc.mono hsub) hps hgp hiwr hiXr hixi
    henergy hsecond hxi (fun y hy => hpt y ⟨hε.trans_le hy.1,hy.2.trans hbB⟩)
  dsimp only [ρ,δ,c4,U,X,w,gb,ps,s,Function.comp_apply,id_eq] at hh ⊢
  convert hh using 1
  unfold psiSourceConstant
  ring

end CriticalCollapse.MgEndB
