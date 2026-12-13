module

public import CriticalCollapse.Proofs.MgEndB.SourceActual
public import CriticalCollapse.Proofs.MgEndB.SourceSetIntegral
public import CriticalCollapse.Proofs.Mgi284.H2Hardy

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory
open scoped ENNReal
open Mg155 Cont180 Mgd230 Mgv242 Mgp282 Mgh1290 Mgh1o297 Mgh2292

/-- MG-PSI-SOURCE#sharp, H4MG-CLOSE L192–202: the actual source
integral on every radial subinterval, from the full-slice H1–H3 inputs.
The coefficient c4 is derived at the supplied constants. -/
theorem psi_source_set {I : Set ℝ} {k : ℕ} {Λ R Rmax a ρ₀ t A At E S : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (ha2 : a ≤ 2*ρ₀) (ht : t ∈ Ico 0 a)
    (hA : 0 ≤ A) (hAt : 0 ≤ At) (hE : 0 ≤ E)
    (hIm : MeasurableSet I) (hI : I ⊆ Ioc 0 (r (t,a)))
    (hRmax : 0 ≤ Rmax) (hIR : ∀ y ∈ I, y ≤ Rmax) (hS : 0 ≤ S)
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
    (∫⁻ y in I, ENNReal.ofReal (y^(1-ρ)*sourceG U gb X (uB D r t,y)^2)) ≤
      ENNReal.ofReal (psiSourceConstant Λ δ ρ A At E S 1 Rmax) +
      ENNReal.ofReal (60*c4^2)*(∫⁻ y in I, ENNReal.ofReal (y^5*partialV U ps (uB D r t,y)^2)) +
      ENNReal.ofReal (240*c4^2)*(∫⁻ y in I, ENNReal.ofReal (y^3*ps (uB D r t,y)^2)) := by
  intro ρ δ c4 U X w gb ps
  have ha : 0 < a := ht.1.trans_lt ht.2
  let s := uB D r t
  let B := r (t,a)
  have hp0 : (t,a) ∈ deltaP a := mem_deltaP_iff.mpr ⟨ht.1,ht.2.le,le_rfl,ht.2⟩
  have hB0 : 0 ≤ B := (hd.2.2.2.2.2.2.1 _ (hDp hp0)).1
  have hsub : I ⊆ Icc 0 B := fun y hy => ⟨(hI hy).1.le,(hI hy).2⟩
  have hmap : MapsTo (fun y:ℝ => (s,y)) (Icc 0 B) U := by
    intro y hy
    obtain ⟨v,_,hp,he⟩ := section_mem hΛ hd hDp hv ⟨le_rfl,ha⟩ ht hy
    exact ⟨(t,v),hp,he⟩
  have hmapOff : MapsTo (fun y:ℝ => (s,y)) I
      (BondiS210.bondiImage D r (deltaP a \ centerLine)) := by
    intro y hy
    exact cutoffBondi_subset_sdiff hd hDp hv ht.1 ht.2 (hI hy).1
      ⟨t,⟨ht.1,le_rfl⟩,rfl,⟨le_rfl,(hI hy).2⟩⟩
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
  have hh := source_set_integral hIm hI hB0 hRmax hIR (ρ := ρ) (by norm_num [ρ]) hS
    (hwr.mono hsub) (hXr.mono hsub) (hxc.mono hsub) hps hgp hiwr hiXr hixi
    henergy hsecond hxi (fun y hy => hpt y (hI hy))
  dsimp only [ρ,δ,c4,U,X,w,gb,ps,s,Function.comp_apply,id_eq] at hh ⊢
  convert hh using 1
  congr 2
  unfold psiSourceConstant
  ring

end CriticalCollapse.MgEndB
