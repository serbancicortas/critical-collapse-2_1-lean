module

public import CriticalCollapse.Proofs.MgEndB.PsiEnergies
public import CriticalCollapse.Proofs.MgEndB.MovingSlice
public import CriticalCollapse.Proofs.Mgh2292.EnergyIdentity

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Filter Topology MeasureTheory Mg155 Cont180 Mgd230 Mgv242 Mgp282 Mgh1290 Mgh1o297 Mgh2292

/-- MG-PSIp#gronwall: the actual cutoff region has continuous moving
radial sections in Bondi time. This includes both time endpoints and
identifies the inverse time exactly, for Fubini and Gronwall. -/
theorem psi_cutoff_coordinates {k : ℕ} {Λ R a ρ₀ u ε : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ×ℝ)} {Ω r φ : ℝ×ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (ha2 : a ≤ 2*ρ₀) (hu : u ∈ Ico 0 a) (hε : ε ∈ Ioc 0 (r (u,a))) :
    let su := uB D r u
    let T := Function.invFunOn (uB D r) (Icc 0 a)
    let B := fun s => r (T s,a)
    (∀ s ∈ Icc 0 su, T s ∈ Icc 0 u ∧ uB D r (T s) = s) ∧
    ContinuousOn B (Icc 0 su) ∧
    (∀ s ∈ Icc 0 su, ε ≤ B s ∧ B s ≤ R) ∧
    cutoffBondi D r a u ε = {q | q.1 ∈ Icc 0 su ∧ q.2 ∈ Icc ε (B q.1)} := by
  intro su T B
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hmono := uB_strictMono hd hDp hΛ ha.le
  have hz : uB D r 0 = 0 := by simp [uB]
  have htime : ∀ s ∈ Icc 0 su, T s ∈ Icc 0 u ∧ uB D r (T s) = s := by
    intro s hs
    obtain ⟨t,ht,he⟩ := uB_exists_time hd hΛ hDp hv ⟨le_rfl,ha⟩ hu.1 hu.2 (by simpa only [hz] using hs)
    have hT : T s = t := by
      dsimp only [T]
      rw [← he]
      exact hmono.injOn.leftInvOn_invFunOn ⟨ht.1,ht.2.trans hu.2.le⟩
    rw [hT]
    exact ⟨ht,he⟩
  have hTI : ∀ s ∈ Icc 0 su, T s ∈ Ico 0 a :=
    fun s hs => ⟨(htime s hs).1.1,(htime s hs).1.2.trans_lt hu.2⟩
  have hmapT : MapsTo (fun s => (T s,a)) (Icc 0 su) D := by
    intro s hs
    exact hDp (mem_deltaP_iff.mpr ⟨(hTI s hs).1,(hTI s hs).2.le,le_rfl,(hTI s hs).2⟩)
  have hTc : ContinuousOn T (Icc 0 su) :=
    (Gt36P.Chart.gt36_continuousOn_invFunOn isCompact_Icc
      (uB_continuous hd hDp hΛ ha.le) hmono.injOn).mono
      (fun s hs => ⟨T s,⟨(hTI s hs).1,(hTI s hs).2.le⟩,(htime s hs).2⟩)
  have hBc : ContinuousOn B (Icc 0 su) :=
    hd.2.2.2.2.2.1.2.2.2.1.continuousOn.comp (hTc.prodMk continuousOn_const) hmapT
  have hrad : ∀ s ∈ Icc 0 su, ε ≤ B s ∧ B s ≤ R := by
    intro s hs
    constructor
    · exact hε.2.trans (radius_decreasing hd hΛ hDp hv (hTI s hs) hρ hm ha2
        (t:=u) ⟨(htime s hs).1.2,hu.2⟩ hu.2.le le_rfl)
    · have hp : (T s,a) ∈ D := hmapT hs
      have hh := (BpMon4.gt08_radiusFlatBound hd hΛ hp).2
      dsimp only [B]
      linarith only [hh,ha2,hρ.2,(htime s hs).1.1]
  refine ⟨htime,hBc,hrad,?_⟩
  ext q
  constructor
  · rintro ⟨t,ht,he,hy⟩
    have htI : t ∈ Icc 0 a := ⟨ht.1,ht.2.trans hu.2.le⟩
    have hs : q.1 ∈ Icc 0 su := by
      rw [he]
      exact ⟨by simpa only [hz] using hmono.monotoneOn ⟨le_rfl,ha.le⟩ htI ht.1,
        hmono.monotoneOn htI ⟨hu.1,hu.2.le⟩ ht.2⟩
    have htEq : T q.1 = t := by
      dsimp only [T]
      rw [he]
      exact hmono.injOn.leftInvOn_invFunOn htI
    exact ⟨hs,by simpa only [B,htEq] using hy⟩
  · intro hq
    exact ⟨T q.1,(htime q.1 hq.1).1,(htime q.1 hq.1).2.symm,hq.2⟩

end CriticalCollapse.MgEndB
