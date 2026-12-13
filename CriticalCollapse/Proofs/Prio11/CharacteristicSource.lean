module

public import CriticalCollapse.Proofs.Prio11.CharacteristicCoordinate
public import CriticalCollapse.Proofs.Prio11.CharacteristicRay

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.Prio11
open Set

/-- Source L.2303-2328, L.2681-2695 and L.2779: the actual source
characteristic data, on two background charts, supply every renormalized
coordinate clause. The two background ODEs come from the frozen solutions;
the perturbed ODEs come from the prescribed Ray equations. Radius derivative
matching comes from the raw source radius chart identity. No perturbed
spacetime solution, quotient identity or coordinate identity is assumed. -/
theorem characteristicCoordinate_from_source_data {n : ℕ} (hn : 1 ≤ n)
    {u VC V₀ W ε q Λ : ℝ} {I : Set ℝ} (huI : u ∈ I)
    (hu : u < 0) (hVC : VC < 0) (hV₀ : 0 < V₀) (hVW : VC < W) (hWV₀ : W ≤ V₀)
    {ΩI rI φI ΩE rE φE : ℝ × ℝ → ℝ}
    (hsolI : IsDoubleNullSolution 3 Λ (I ×ˢ Ico u 0) ΩI rI φI)
    (hsolE : IsDoubleNullSolution 3 Λ (I ×ˢ Icc VC V₀) ΩE rE φE)
    (hrposI : ∀ p ∈ I ×ˢ Ico u 0, 0 < partialV (I ×ˢ Ico u 0) rI p)
    (hrposE : ∀ p ∈ I ×ˢ Icc VC V₀, 0 < partialV (I ×ˢ Icc VC V₀) rE p)
    {ΩoldI roldI φoldI ΩoldE roldE φoldE : ℝ → ℝ}
    (hΩoldI : ContDiffOn ℝ 1 ΩoldI (Ico u 0))
    (hΩoldE : ContDiffOn ℝ 1 ΩoldE (Icc VC V₀))
    (hΩoldIpos : ∀ x ∈ Ico u 0, 0 < ΩoldI x)
    (hΩoldEpos : ∀ x ∈ Icc VC V₀, 0 < ΩoldE x)
    (hDataI : ∀ x ∈ Ico u 0, roldI x = rI (u,x) ∧ φoldI x = (1-ε)*φI (u,x))
    (hDataE : ∀ x ∈ Icc VC V₀, roldE x = rE (u,x) ∧ φoldE x = (1-ε)*φE (u,x))
    (hRayI : ∀ x ∈ Ico u 0,
      derivWithin (fun t => Real.log (ΩoldI t)) (Ico u 0) x*derivWithin roldI (Ico u 0) x =
        iteratedDerivWithin 2 roldI (Ico u 0) x+roldI x*(derivWithin φoldI (Ico u 0) x)^2)
    (hRayE : ∀ x ∈ Icc VC V₀,
      derivWithin (fun t => Real.log (ΩoldE t)) (Icc VC V₀) x*derivWithin roldE (Icc VC V₀) x =
        iteratedDerivWithin 2 roldE (Icc VC V₀) x+roldE x*(derivWithin φoldE (Icc VC V₀) x)^2)
    (hbase : ΩI (u,u) = 1) (hbaseε : ΩoldI u = 1)
    (hrbase : partialV (I ×ˢ Ico u 0) rI (u,u) = 1/2)
    (hmap : ∀ V ∈ Icc VC W, GammaCe.inverseOutgoingChart n V ∈ Ico u 0)
    (hradius : ∀ V ∈ Icc VC W, rE (u,V) = rI (u,GammaCe.inverseOutgoingChart n V))
    (hΩmatch : ΩE (u,VC) = GammaCe.outgoingJacobian n VC*
      ΩI (u,GammaCe.inverseOutgoingChart n VC))
    (hΩoldmatch : ΩoldE VC = GammaCe.outgoingJacobian n VC*
      ΩoldI (GammaCe.inverseOutgoingChart n VC)) :
    let S := Icc VC V₀
    let γ := fun v => ΩE (u,v)/derivWithin (fun v => rE (u,v)) S v
    let F := fun v => ∫ t in (0 : ℝ)..v, (2*|u|^q/γ t)^(ε*(2-ε))
    let T := F '' S
    let V := Function.invFunOn F S
    let Ωnew := fun w => ΩoldE (V w)*derivWithin V T w
    (∀ v ∈ S, derivWithin (fun v => Real.log (ΩoldE v)) S v =
      derivWithin (fun v => Real.log (ΩE (u,v))) S v-
        ε*(2-ε)*derivWithin (fun v => Real.log (γ v)) S v) ∧
    (∀ v ∈ S, F v = ∫ t in (0 : ℝ)..v, (2*|u|^q/γ t)^(ε*(2-ε))) ∧
    (∀ w ∈ T, Ωnew w = |u|^(-ε*q*(2-ε))*ΩE (u,V w)) ∧
    (∀ w ∈ T, derivWithin (fun w => Real.log (Ωnew w)) T w =
      derivWithin V T w*derivWithin (fun v => Real.log (ΩE (u,v))) S (V w)) ∧
    ContDiffOn ℝ 4 F S ∧ ContDiffOn ℝ 4 V T ∧
    ContDiffOn ℝ 3 (fun w => Real.log (Ωnew w)) T ∧
    (∀ j : ℕ, ∀ w ∈ T, iteratedDerivWithin j (fun w => Real.log (Ωnew w)) T w =
      iteratedDerivWithin j
        (fun w => -ε*q*(2-ε)*Real.log |u|+Real.log (ΩE (u,V w))) T w) ∧
    ContDiffOn ℝ 3 (fun w => φoldE (V w)) T ∧
    ContDiffOn ℝ 4 (fun w => roldE (V w)) T ∧
    (∀ j : ℕ, ∀ w ∈ T,
      iteratedDerivWithin j (fun w => φoldE (V w)) T w =
        iteratedDerivWithin j (fun w => (1-ε)*φE (u,V w)) T w ∧
      iteratedDerivWithin j (fun w => roldE (V w)) T w =
        iteratedDerivWithin j (fun w => rE (u,V w)) T w) := by
  have hVE := hVC.trans hV₀
  have hmI : MapsTo (fun t => (u,t)) (Ico u 0) (I ×ˢ Ico u 0) := fun t ht => ⟨huI,ht⟩
  have hmE : MapsTo (fun t => (u,t)) (Icc VC V₀) (I ×ˢ Icc VC V₀) := fun t ht => ⟨huI,ht⟩
  have traceI {m : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ m f (I ×ˢ Ico u 0)) :
      ContDiffOn ℝ m (fun t => f (u,t)) (Ico u 0) :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) hmI
  have traceE {m : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ m f (I ×ˢ Icc VC V₀)) :
      ContDiffOn ℝ m (fun t => f (u,t)) (Icc VC V₀) :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) hmE
  have hdI : ∀ x ∈ Ico u 0,
      derivWithin (fun t => rI (u,t)) (Ico u 0) x = partialV (I ×ˢ Ico u 0) rI (u,x) := by
    intro x hx
    simpa only [Function.iterate_one,iteratedDerivWithin_one] using
      (GGGou2.iterate_partialV_edge (uniqueDiffOn_Ico u 0) hsolI.2.1 huI 1
        (hsolI.2.2.2.1.of_le (by norm_num)) x hx).symm
  have hdE : ∀ x ∈ Icc VC V₀,
      derivWithin (fun t => rE (u,t)) (Icc VC V₀) x = partialV (I ×ˢ Icc VC V₀) rE (u,x) := by
    intro x hx
    simpa only [Function.iterate_one,iteratedDerivWithin_one] using
      (GGGou2.iterate_partialV_edge (uniqueDiffOn_Icc hVE) hsolE.2.1 huI 1
        (hsolE.2.2.2.1.of_le (by norm_num)) x hx).symm
  have hpI : ∀ x ∈ Ico u 0, 0 < derivWithin (fun t => rI (u,t)) (Ico u 0) x := by
    intro x hx
    rw [hdI x hx]
    exact hrposI _ (hmI hx)
  have hpE : ∀ x ∈ Icc VC V₀, 0 < derivWithin (fun t => rE (u,t)) (Icc VC V₀) x := by
    intro x hx
    rw [hdE x hx]
    exact hrposE _ (hmE hx)
  have hOI := characteristicODE_of_prescribed_ray (uniqueDiffOn_Ico u 0)
    ((traceI hsolI.2.2.2.2.1).differentiableOn (by norm_num)) hΩoldI hΩoldIpos
    (fun x hx => (hpI x hx).ne') hDataI hRayI
  have hOE := characteristicODE_of_prescribed_ray (uniqueDiffOn_Icc hVE)
    ((traceE hsolE.2.2.2.2.1).differentiableOn (by norm_num)) hΩoldE hΩoldEpos
    (fun x hx => (hpE x hx).ne') hDataE hRayE
  have hx : VC ∈ Icc VC W := ⟨le_rfl,hVW.le⟩
  have hxE : VC ∈ Icc VC V₀ := ⟨le_rfl,hVE.le⟩
  have hdr := GammaCe.partialV_chart_change hVW
    (fun y hy => hmI (hmap y hy))
    (fun y hy => hmE ⟨hy.1,hy.2.trans hWV₀⟩)
    (hsolI.2.2.2.1.differentiableOn (by norm_num) _ (hmI (hmap VC hx)))
    (hsolE.2.2.2.1.differentiableOn (by norm_num) _ (hmE hxE))
    (GammaCe.inverseOutgoingChart_hasDerivAt n VC) hradius
  have hrmatchTrace : derivWithin (fun t => rE (u,t)) (Icc VC V₀) VC =
      GammaCe.outgoingJacobian n VC*
        derivWithin (fun t => rI (u,t)) (Ico u 0) (GammaCe.inverseOutgoingChart n VC) := by
    rw [hdE VC hxE,hdI _ (hmap VC hx)]
    exact hdr
  have hcoord := characteristicCoordinate_of_twoChart_data (q := q) hu hVC.le hV₀ (hmap VC hx)
    (GammaCe.outgoingJacobian_pos hn hVC) ((traceI hsolI.2.2.2.1).of_le (by norm_num))
    (traceE hsolE.2.2.2.1) (traceE hsolE.2.2.1)
    (fun x hx => hsolI.2.2.2.2.2.1 _ (hmI hx)) hΩoldIpos
    (fun x hx => hsolE.2.2.2.2.2.1 _ (hmE hx)) hΩoldEpos hpI hpE
    (background_characteristicODE huI (uniqueDiffOn_Ico u 0) hsolI hrposI) hOI
    (background_characteristicODE huI (uniqueDiffOn_Icc hVE) hsolE hrposE) hOE
    hbase hbaseε (by rw [hdI u ⟨le_rfl,hu⟩]; exact hrbase) hΩmatch hΩoldmatch hrmatchTrace
  dsimp only at hcoord ⊢
  obtain ⟨hbad,hdef,hnorm,hlog,hF,hV,hreg,hjets⟩ := hcoord
  let S := Icc VC V₀
  let γ := fun v => ΩE (u,v)/derivWithin (fun v => rE (u,v)) S v
  let F := fun v => ∫ t in (0 : ℝ)..v, (2*|u|^q/γ t)^(ε*(2-ε))
  let T := F '' S
  let V := Function.invFunOn F S
  change ContDiffOn ℝ 4 V T at hV
  have hInvMap : MapsTo V T S := fun _ hw => Function.invFunOn_mem hw
  have hφeq : EqOn (fun w => φoldE (V w)) (fun w => (1-ε)*φE (u,V w)) T :=
    fun w hw => (hDataE _ (hInvMap hw)).2
  have hreq : EqOn (fun w => roldE (V w)) (fun w => rE (u,V w)) T :=
    fun w hw => (hDataE _ (hInvMap hw)).1
  refine ⟨hbad,hdef,hnorm,hlog,hF,hV,hreg,hjets,?_,?_,?_⟩
  · exact (contDiffOn_const.mul ((traceE hsolE.2.2.2.2.1).comp
      (hV.of_le (by norm_num)) hInvMap)).congr (fun w hw => hφeq hw)
  · exact ((traceE hsolE.2.2.2.1).comp hV hInvMap).congr (fun w hw => hreq hw)
  · intro j w hw
    exact ⟨iteratedDerivWithin_congr hφeq hw,iteratedDerivWithin_congr hreq hw⟩

end CriticalCollapse.Prio11
