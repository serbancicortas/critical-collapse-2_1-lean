module

public import CriticalCollapse.Proofs.MgEndB.RadialCutoffLimit

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Filter Topology MeasureTheory

/-- MG-PSIp#gronwall, MASS-GAP L1162: the actual type of simultaneous
radial exhaustion needed for slice and area energies. Uniform cutoff
bounds imply integrability, the exact factor thirteen, and both full
positive-cutoff limits, without assuming any uncut integrability. -/
theorem joint_radial_exhaustion {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {S : Set α} {T : Set β}
    {f r : α → ℝ} {g s : β → ℝ} {e : ℝ → ℝ} {b a E : ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hr : Measurable r) (hs : Measurable s)
    (hb : 0 < b) (hE : 0 ≤ E)
    (hr0 : ∀ x ∈ S, 0 ≤ r x) (hs0 : ∀ x ∈ T, 0 ≤ s x)
    (hf0 : ∀ x ∈ S, 0 ≤ f x) (hg0 : ∀ x ∈ T, 0 ≤ g x)
    (hfz : ∀ x ∈ S, r x = 0 → f x = 0) (hgz : ∀ x ∈ T, s x = 0 → g x = 0)
    (hfi : ∀ ε ∈ Ioc 0 b, IntegrableOn f (S ∩ {x | ε ≤ r x}) μ)
    (hgi : ∀ ε ∈ Ioc 0 b, IntegrableOn g (T ∩ {x | ε ≤ s x}) ν)
    (he : Tendsto e (𝓝[>] 0) (𝓝 0))
    (hbound : ∀ ε ∈ Ioc 0 b,
      (∫ x in S ∩ {x | ε ≤ r x}, f x ∂μ)+(∫ x in T ∩ {x | ε ≤ s x}, g x ∂ν) ≤
        13*(a+e ε)*E) :
    IntegrableOn f S μ ∧ IntegrableOn g T ν ∧
    (∫ x in S, f x ∂μ)+(∫ x in T, g x ∂ν) ≤ 13*a*E ∧
    Tendsto (fun ε:ℝ => ∫ x in S ∩ {x | ε ≤ r x}, f x ∂μ) (𝓝[>] 0) (𝓝 (∫ x in S, f x ∂μ)) ∧
    Tendsto (fun ε:ℝ => ∫ x in T ∩ {x | ε ≤ s x}, g x ∂ν) (𝓝[>] 0) (𝓝 (∫ x in T, g x ∂ν)) := by
  let εn : ℕ → ℝ := fun n => b/(n+1:ℝ)
  have hεn : ∀ n, εn n ∈ Ioc 0 b := by
    intro n
    exact ⟨div_pos hb (by positivity),div_le_self hb.le (by exact_mod_cast Nat.succ_pos n)⟩
  have hεmono : Antitone εn := by
    intro m n hmn
    exact div_le_div_of_nonneg_left hb.le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hmn)
  have hεlim : Tendsto εn atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall (fun n => (hεn n).1)⟩
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
  let K := fun n => S ∩ {x | εn n ≤ r x}
  let L := fun n => T ∩ {x | εn n ≤ s x}
  have hKm n : MeasurableSet (K n) := hS.inter (measurableSet_le measurable_const hr)
  have hLm n : MeasurableSet (L n) := hT.inter (measurableSet_le measurable_const hs)
  have hKmono : Monotone K := fun m n hmn x hx => ⟨hx.1,(hεmono hmn).trans hx.2⟩
  have hLmono : Monotone L := fun m n hmn x hx => ⟨hx.1,(hεmono hmn).trans hx.2⟩
  have hKU : (⋃ n, K n) = S ∩ {x | 0 < r x} := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact ⟨hn.1,(hεn n).1.trans_le hn.2⟩
    · intro hx
      obtain ⟨n,hn⟩ := exists_nat_gt (b/r x)
      have heps : εn n ≤ r x := by
        dsimp only [εn]
        rw [div_le_iff₀ (by positivity)]
        have hh := (div_lt_iff₀ hx.2).mp (hn.trans (by linarith : (n:ℝ) < n+1))
        nlinarith only [hh]
      exact mem_iUnion.mpr ⟨n,hx.1,heps⟩
  have hLU : (⋃ n, L n) = T ∩ {x | 0 < s x} := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact ⟨hn.1,(hεn n).1.trans_le hn.2⟩
    · intro hx
      obtain ⟨n,hn⟩ := exists_nat_gt (b/s x)
      have heps : εn n ≤ s x := by
        dsimp only [εn]
        rw [div_le_iff₀ (by positivity)]
        have hh := (div_lt_iff₀ hx.2).mp (hn.trans (by linarith : (n:ℝ) < n+1))
        nlinarith only [hh]
      exact mem_iUnion.mpr ⟨n,hx.1,heps⟩
  obtain ⟨hif,hig,hh⟩ := psi_joint_exhaustion hKm hLm hKmono hLmono
    (fun n => hfi _ (hεn n)) (fun n => hgi _ (hεn n))
    (fun x hx => hf0 x (hKU ▸ hx).1) (fun x hx => hg0 x (hLU ▸ hx).1) hE
    (he.comp hεlim) (fun n => hbound _ (hεn n))
  have hsubK : (⋃ n,K n) ⊆ S := by rw [hKU]; exact inter_subset_left
  have hsubL : (⋃ n,L n) ⊆ T := by rw [hLU]; exact inter_subset_left
  obtain ⟨hifS,heqf⟩ := integrableOn_extend_zero hS (MeasurableSet.iUnion hKm) hsubK hif (fun x hx => by
    apply hfz x hx.1
    have hn : ¬ 0 < r x := fun hp => hx.2 (hKU ▸ ⟨hx.1,hp⟩)
    exact le_antisymm (not_lt.mp hn) (hr0 x hx.1))
  obtain ⟨higT,heqg⟩ := integrableOn_extend_zero hT (MeasurableSet.iUnion hLm) hsubL hig (fun x hx => by
    apply hgz x hx.1
    have hn : ¬ 0 < s x := fun hp => hx.2 (hLU ▸ ⟨hx.1,hp⟩)
    exact le_antisymm (not_lt.mp hn) (hs0 x hx.1))
  refine ⟨hifS,higT,?_,radial_cutoff_tendsto hS hr hifS hr0 hfz,
    radial_cutoff_tendsto hT hs higT hs0 hgz⟩
  rwa [← heqf,← heqg] at hh

end CriticalCollapse.MgEndB
