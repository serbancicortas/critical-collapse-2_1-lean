module

public import CriticalCollapse.Proofs.Prio11.CharacteristicSource

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.Prio11
open Set

/-- Source L.791-795: differentiating a fixed-u trace on
its original cone agrees with the frozen derivative on the original domain. -/
theorem source_trace_partialV {D : Set (ℝ × ℝ)} {S : Set ℝ} {u : ℝ}
    (hS : UniqueDiffOn ℝ S) (hcone : MapsTo (fun x => (u,x)) S D)
    {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f D) :
    ∀ x ∈ S, derivWithin (fun t => f (u,t)) S x = partialV D f (u,x) := by
  intro x hx
  exact ((hf _ (hcone hx)).hasFDerivWithinAt.comp_hasDerivWithinAt x
    ((hasDerivWithinAt_const x S u).prodMk (hasDerivWithinAt_id x S)) hcone).derivWithin
      (hS x hx)

/-- Source L.791-795: the second outgoing trace derivative is computed
on the original background domain, including one-sided cone endpoints. -/
theorem source_trace_partialV_second {D : Set (ℝ × ℝ)} {S : Set ℝ} {u : ℝ}
    (hS : UniqueDiffOn ℝ S) (hD : UniqueDiffOn ℝ D)
    (hcone : MapsTo (fun x => (u,x)) S D)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) :
    ∀ x ∈ S, iteratedDerivWithin 2 (fun t => f (u,t)) S x =
      partialV D (partialV D f) (u,x) := by
  have h1 := source_trace_partialV hS hcone (hf.differentiableOn (by norm_num))
  have h2 := source_trace_partialV hS hcone
    ((DoubleNull.contDiffOn_partialV (n := 1) hf hD).differentiableOn (by norm_num))
  intro x hx
  have he := iteratedDerivWithin_congr (fun t ht => h1 t ht) hx (n := 1)
  simp only [iteratedDerivWithin_one] at he
  simpa only [show (2 : ℕ) = 1+1 from rfl, iteratedDerivWithin_succ,
    iteratedDerivWithin_one, iteratedDerivWithin_zero] using he.trans (h2 x hx)

/-- Source L.791-795 and L.2311-2328: the original frozen background
solution yields the characteristic lapse ODE on its actual cone. Only cone
containment is required; no rectangular enlargement of the source is used. -/
theorem background_characteristicODE_on_source {Λ u : ℝ}
    {D : Set (ℝ × ℝ)} {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hcone : MapsTo (fun x => (u,x)) S D)
    (hrpos : ∀ x ∈ S, 0 < partialV D r (u,x)) :
    ∀ x ∈ S, HasDerivWithinAt (fun t => Real.log (Ω (u,t)))
      (Eps290.raychaudhuriCoefficient S 0 (fun t => r (u,t)) (fun t => φ (u,t)) x) S x := by
  have htrace {m : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ m f D) :
      ContDiffOn ℝ m (fun t => f (u,t)) S :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) hcone
  have hω : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) D :=
    hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have hd := source_trace_partialV hS hcone
    (hsol.2.2.2.1.differentiableOn (by norm_num))
  apply characteristicODE_of_prescribed_ray (ε := 0)
    (rold := fun t => r (u,t)) (φold := fun t => φ (u,t)) hS
    ((htrace hsol.2.2.2.2.1).differentiableOn (by norm_num))
    ((htrace hsol.2.2.1).of_le (by norm_num))
    (fun x hx => hsol.2.2.2.2.2.1 _ (hcone hx))
    (fun x hx => by rw [hd x hx]; exact (hrpos x hx).ne')
    (fun _ _ => ⟨rfl,by simp⟩)
  intro x hx
  rw [source_trace_partialV hS hcone (hω.differentiableOn (by norm_num)) x hx,
    hd x hx, source_trace_partialV_second hS hsol.2.1 hcone
      (hsol.2.2.2.1.of_le (by norm_num)) x hx,
    source_trace_partialV hS hcone (hsol.2.2.2.2.1.differentiableOn (by norm_num)) x hx]
  have hp := hcone hx
  have hEq := hsol.2.2.2.2.2.2 (u,x) hp
  have hc := (BPIds2.gt04_constraints_of_ray hsol.2.1
    (hsol.2.2.2.1.of_le (by norm_num)) (hsol.2.2.1.of_le (by norm_num)) hp
    (hsol.2.2.2.2.2.1 _ hp) hEq.2.2.2.1 hEq.2.2.2.2).2
  unfold GT03.constraintV at hc
  linarith

/-- Source L.2303-2328, L.2681-2695 and L.2779, on the original domains: the actual source
characteristic data, on two background charts, supply every renormalized
coordinate clause. The two background ODEs come from the frozen solutions;
the perturbed ODEs come from the prescribed Ray equations. Radius derivative
matching comes from the raw source radius chart identity. No perturbed
spacetime solution, quotient identity or coordinate identity is assumed. -/
theorem characteristicCoordinate_on_source_domains {n : ℕ} (hn : 1 ≤ n)
    {u VC V₀ W ε q Λ : ℝ} {DI DE : Set (ℝ × ℝ)}
    (hu : u < 0) (hVC : VC < 0) (hV₀ : 0 < V₀) (hVW : VC < W) (hWV₀ : W ≤ V₀)
    {ΩI rI φI ΩE rE φE : ℝ × ℝ → ℝ}
    (hsolI : IsDoubleNullSolution 3 Λ DI ΩI rI φI)
    (hsolE : IsDoubleNullSolution 3 Λ DE ΩE rE φE)
    (hconeI : MapsTo (fun x => (u,x)) (Ico u 0) DI)
    (hconeE : MapsTo (fun x => (u,x)) (Icc VC V₀) DE)
    (hrposI : ∀ x ∈ Ico u 0, 0 < partialV DI rI (u,x))
    (hrposE : ∀ x ∈ Icc VC V₀, 0 < partialV DE rE (u,x))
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
    (hrbase : partialV DI rI (u,u) = 1/2)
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
  have hmI := hconeI
  have hmE := hconeE
  have traceI {m : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ m f DI) :
      ContDiffOn ℝ m (fun t => f (u,t)) (Ico u 0) :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) hmI
  have traceE {m : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ m f DE) :
      ContDiffOn ℝ m (fun t => f (u,t)) (Icc VC V₀) :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) hmE
  have hdI := source_trace_partialV (uniqueDiffOn_Ico u 0) hconeI
    (hsolI.2.2.2.1.differentiableOn (by norm_num))
  have hdE := source_trace_partialV (uniqueDiffOn_Icc hVE) hconeE
    (hsolE.2.2.2.1.differentiableOn (by norm_num))
  have hpI : ∀ x ∈ Ico u 0, 0 < derivWithin (fun t => rI (u,t)) (Ico u 0) x := by
    intro x hx
    rw [hdI x hx]
    exact hrposI x hx
  have hpE : ∀ x ∈ Icc VC V₀, 0 < derivWithin (fun t => rE (u,t)) (Icc VC V₀) x := by
    intro x hx
    rw [hdE x hx]
    exact hrposE x hx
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
    (background_characteristicODE_on_source (uniqueDiffOn_Ico u 0) hsolI hconeI hrposI) hOI
    (background_characteristicODE_on_source (uniqueDiffOn_Icc hVE) hsolE hconeE hrposE) hOE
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
