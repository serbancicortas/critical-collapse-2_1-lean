module

public import CriticalCollapse.Proofs.MgEndB.PsiOwner

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Filter Topology MeasureTheory Mg155 Cont180 Mgd230 Mgv242 Mgp282 Mgh1290 Mgh1o297

/-- Graph node MG-PSIp#gronwall (MASS-GAP L1155–1163): all source
clauses, including the scalar inequality, both uniform cutoff bounds, both
actual full cutoff limits and the pointwise derivative bound, at literal
CG sharp and fixed C4. Only the source H1–H3 sharp setting is assumed. -/
theorem mgPsiPrimeGronwall_sharp {k : ℕ} {Λ R a ρ₀ A At E S : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ×ℝ)} {Ω r φ : ℝ×ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (ha : 0 < a) (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (ha2 : a ≤ 2*ρ₀)
    (hA : 0 ≤ A) (hAt : 0 ≤ At) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hpt : ∀ q ∈ bondiDomain D r 0 a, |q.2*bondiX D r φ a q| ≤ A)
    (hptw : ∀ q ∈ bondiDomain D r 0 a, 0 < q.2 →
      |bondiX D r φ a q| ≤ (A+At)*q.2^(-1+(1/100:ℝ)/2))
    (hens : ∀ t ∈ Ico 0 a,
      (∫ y in (0:ℝ)..r (t,a), y*partialV (bondiImage D r a) (bondiW D r φ a) (uB D r t,y)^2) ≤ E^2 ∧
      (∫ y in (0:ℝ)..r (t,a),
        (bondiW D r φ a (uB D r t,y)-bondiGamBar D r a (uB D r t,y)*bondiX D r φ a (uB D r t,y))^2/y) ≤ E^2 ∧
      (∫ y in (0:ℝ)..r (t,a), y*partialV (bondiImage D r a) (bondiX D r φ a) (uB D r t,y)^2) ≤ S) :
    let σ : ℝ := 1/100
    let δ := 1-Elem.dataMass Λ R d ρ₀
    let c4 := |Λ| * (4*(A+At)/(δ*Real.sqrt σ))*E/2
    let CG := psiSourceConstant Λ δ σ A At E S (uB D r a) R+240*c4^2*R^5*uB D r a*E^2
    let C4 := 3*|Λ| *R/δ+25*(2*|Λ| *A^2/δ)^2*R^3+|Λ| /δ*(2/σ)^2*R+1500*c4^2*R^(5+σ)
    let I := psiSlice D r φ a σ 0 0
    let K := Real.sqrt (13*(I+25*CG)*Real.exp (C4*a))
    (∀ u ∈ Ico 0 a, ∃ e : ℝ → ℝ,
      Tendsto e (𝓝[>] 0) (𝓝 0) ∧
      (∀ ε ∈ Ioc 0 (r (u,a)),
        (psiSlice D r φ a σ ε u+psiCutoffBulk D r φ a σ ε u/12 ≤ I+25*CG+e ε+
          C4*(∫ s in (0:ℝ)..uB D r u, psiSlice D r φ a σ ε (Function.invFunOn (uB D r) (Icc 0 a) s))) ∧
        psiSlice D r φ a σ ε u ≤ (I+25*CG+e ε)*Real.exp (C4*uB D r u) ∧
        psiCutoffBulk D r φ a σ ε u ≤ 12*(I+25*CG+e ε)*Real.exp (C4*uB D r u)) ∧
      Tendsto (fun ε => psiSlice D r φ a σ ε u) (𝓝[>] 0) (𝓝 (psiSlice D r φ a σ 0 u)) ∧
      Tendsto (fun ε => psiCutoffBulk D r φ a σ ε u) (𝓝[>] 0) (𝓝 (psiBulk D r φ a σ u))) ∧
    (∀ q ∈ bondiDomain D r 0 a, 0 < q.2 →
      |partialV (bondiImage D r a) (bondiW D r φ a) q| ≤ K*q.2^(-1+σ/2)) := by
  intro σ δ c4 CG C4 I K
  have hcut := psi_cutoff_gronwall hΛ hd hf hρ hm ha hDp hv ha2 hA hAt hE hS hpt hptw hens
  have huncut := psi_uncut_estimates hΛ hd hf hρ hm ha hDp hv ha2 hA hAt hE hS hpt hptw hens
  have hpsi := mgPsiPrime_sharp hΛ hd hf hρ hm ha hDp hv ha2 hA hAt hE hS hpt hptw hens
  refine ⟨?_,hpsi.2⟩
  intro u hu
  obtain ⟨M,_,_,he,hcuts⟩ := hcut u hu
  let e := fun ε:ℝ => (1/2:ℝ)*(1+|Λ| *R^2/δ)*a*ε^(1-σ)*M^2+|Λ| /δ*(2/σ)*M^2*ε^(3-σ)*a
  refine ⟨e,he,?_,(huncut u hu).2.2.2⟩
  intro ε hε
  exact ⟨(hcuts ε hε).1,(hcuts ε hε).2.1,(hcuts ε hε).2.2.1⟩

end CriticalCollapse.MgEndB
