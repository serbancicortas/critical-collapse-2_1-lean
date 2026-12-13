module

public import CriticalCollapse.Proofs.MgEndB.CutoffCoordinates

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Filter Topology MeasureTheory Mg155 Cont180 Mgd230 Mgv242 Mgp282 Mgh1290 Mgh1o297

/-- MG-PSIp#gronwall: the actual positive-cutoff weighted slice energy
is continuous in Bondi time, including both endpoints of every compact
time truncation. No continuity of drPsi at the centre is required. -/
theorem psi_slice_continuous {k : ℕ} {Λ R a ρ₀ u ε σ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ×ℝ)} {Ω r φ : ℝ×ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (ha2 : a ≤ 2*ρ₀) (hu : u ∈ Ico 0 a) (hε : ε ∈ Ioc 0 (r (u,a))) :
    let T := Function.invFunOn (uB D r) (Icc 0 a)
    ContinuousOn (fun s => psiSlice D r φ a σ ε (T s)) (Icc 0 (uB D r u)) := by
  intro T
  have hc := psi_cutoff_coordinates hΛ hd hρ hm hDp hv ha2 hu hε
  have hh := (cutoff_fields_continuousOn (σ:=σ) hΛ hd hDp hv hf hu.1 hu.2 hε.1).2.2.2.2.2.2.2.2.2.2.2
  let F : ℝ×ℝ → ℝ := fun q => q.2^(-σ)*partialV (bondiImage D r a)
    (psi (bondiImage D r a) (bondiW D r φ a)) q^2
  have hF : ContinuousOn F (cutoffBondi D r a u ε) := by
    apply hh.congr
    intro q hq
    dsimp only [F]
    ring
  have hF' : ContinuousOn F {q | q.1 ∈ Icc 0 (uB D r u) ∧
      q.2 ∈ Icc ε (r (T q.1,a))} := by
    rwa [hc.2.2.2] at hF
  have hres := moving_slice_continuous hc.2.1 (fun s hs => (hc.2.2.1 s hs).1) hF'
  apply hres.congr
  intro s hs
  dsimp only [psiSlice,F]
  rw [(hc.1 s hs).2]

end CriticalCollapse.MgEndB
