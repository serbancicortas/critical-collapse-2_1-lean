module

public import CriticalCollapse.Proofs.ReadyD179.Ops
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass Filter Topology
open scoped ENNReal

/-- Graph node C3X-H2: the ordinary Hölder seminorm
is lower semicontinuous for pointwise convergence. -/
theorem holderSemi_lowerSemicontinuous (β : ℝ) (Ω : Set (ℝ × ℝ)) :
    LowerSemicontinuous (fun f : ℝ × ℝ → ℝ => holderSemi β Ω f) := by
  unfold holderSemi
  refine lowerSemicontinuous_iSup fun x => lowerSemicontinuous_iSup fun _hx =>
    lowerSemicontinuous_iSup fun y => lowerSemicontinuous_iSup fun _hy =>
    lowerSemicontinuous_iSup fun _hne => ?_
  exact (ENNReal.continuous_ofReal.comp
    (((continuous_apply x).sub (continuous_apply y)).abs.div_const _)).lowerSemicontinuous

/-- Graph node C3X-H2: the weighted Hölder seminorm
is lower semicontinuous for pointwise convergence. -/
theorem weightedSemi_lowerSemicontinuous (α : ℝ) (Ω : Set (ℝ × ℝ)) :
    LowerSemicontinuous (fun f : ℝ × ℝ → ℝ => weightedSemi α Ω f) := by
  unfold weightedSemi
  refine lowerSemicontinuous_iSup fun x => lowerSemicontinuous_iSup fun _hx =>
    lowerSemicontinuous_iSup fun y => lowerSemicontinuous_iSup fun _hy =>
    lowerSemicontinuous_iSup fun _hd => ?_
  exact (ENNReal.continuous_ofReal.comp
    ((continuous_const.mul ((continuous_apply x).sub (continuous_apply y)).abs).div_const _)).lowerSemicontinuous

/-- Graph node C3X-H2: the sum of the two source
Hölder seminorms is lower semicontinuous for pointwise convergence. -/
theorem zSemi_lowerSemicontinuous (α : ℝ) (Ω : Set (ℝ × ℝ)) :
    LowerSemicontinuous (fun f : ℝ × ℝ → ℝ => zSemi α Ω f) :=
  (holderSemi_lowerSemicontinuous (α-1/2) Ω).add (weightedSemi_lowerSemicontinuous α Ω)

/-- Graph node C3X-H2: a uniform Z-seminorm bound
passes to the pointwise limit, with no loss in the constant. -/
theorem zSemi_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {α : ℝ} {Ω : Set (ℝ × ℝ)} {f : ι → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    {C : ℝ≥0∞} (hfg : ∀ p, Tendsto (fun i => f i p) l (𝓝 (g p)))
    (hC : ∀ᶠ i in l, zSemi α Ω (f i) ≤ C) : zSemi α Ω g ≤ C := by
  exact ((zSemi_lowerSemicontinuous α Ω).isClosed_preimage C).mem_of_tendsto
    (tendsto_pi_nhds.mpr hfg) hC

end CriticalCollapse.Znorm186

namespace CriticalCollapse.Znorm186
open Set ZClass Filter Topology
open scoped ENNReal

/-- Graph node C3X-H2: the same limit principle
needs convergence only on the source domain. -/
theorem zSemi_le_of_tendstoOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {α : ℝ} {Ω : Set (ℝ × ℝ)} {f : ι → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    {C : ℝ≥0∞} (hfg : ∀ p ∈ Ω, Tendsto (fun i => f i p) l (𝓝 (g p)))
    (hC : ∀ᶠ i in l, zSemi α Ω (f i) ≤ C) : zSemi α Ω g ≤ C := by
  classical
  let f' := fun i p => if p ∈ Ω then f i p else 0
  let g' := fun p => if p ∈ Ω then g p else 0
  have hfEq (i : ι) : EqOn (f' i) (f i) Ω := fun p hp => by simp [f',hp]
  have hgEq : EqOn g' g Ω := fun p hp => by simp [g',hp]
  rw [← C3Ab3Full.zSemi_congr hgEq]
  apply zSemi_le_of_tendsto (l := l) (f := f')
  · intro p
    by_cases hp : p ∈ Ω
    · simpa only [f',g',ite_eq_left hp] using hfg p hp
    · simp only [f',g',ite_eq_right hp]
      exact tendsto_const_nhds
  · exact hC.mono fun i hi => by rw [C3Ab3Full.zSemi_congr (hfEq i)]; exact hi

/-- Graph node C3X-H2: simultaneous derivative
families preserve a bound on the sum of their maximum Z seminorms.
This is the limit principle needed for the three rows of Z₂. -/
theorem zSemi_sum_iSup_le_of_tendsto {ι κ : Type*} {W : κ → Type*}
    {l : Filter ι} [l.NeBot] {α : ℝ} {Ω : Set (ℝ × ℝ)} (s : Finset κ)
    {f : ι → ∀ k, W k → ℝ × ℝ → ℝ} {g : ∀ k, W k → ℝ × ℝ → ℝ}
    {C : ℝ≥0∞}
    (hfg : ∀ k w p, Tendsto (fun i => f i k w p) l (𝓝 (g k w p)))
    (hC : ∀ᶠ i in l, ∑ k ∈ s, ⨆ w, zSemi α Ω (f i k w) ≤ C) :
    ∑ k ∈ s, ⨆ w, zSemi α Ω (g k w) ≤ C := by
  have hls : LowerSemicontinuous (fun F : ∀ k, W k → ℝ × ℝ → ℝ =>
      ∑ k ∈ s, ⨆ w, zSemi α Ω (F k w)) := by
    apply lowerSemicontinuous_sum
    intro k _hk
    apply lowerSemicontinuous_iSup
    intro w
    exact (zSemi_lowerSemicontinuous α Ω).comp
      ((continuous_apply w).comp (continuous_apply k))
  exact (hls.isClosed_preimage C).mem_of_tendsto
    (tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun w => tendsto_pi_nhds.mpr (hfg k w)) hC

end CriticalCollapse.Znorm186

namespace CriticalCollapse.Znorm186
open Set ZClass Filter Topology
open scoped ENNReal

/-- Graph node C3X-H2: the joint maximum-and-sum
limit principle requires convergence only on the actual closed domain. -/
theorem zSemi_sum_iSup_le_of_tendstoOn {ι κ : Type*} {W : κ → Type*}
    {l : Filter ι} [l.NeBot] {α : ℝ} {Ω : Set (ℝ × ℝ)} (s : Finset κ)
    {f : ι → ∀ k, W k → ℝ × ℝ → ℝ} {g : ∀ k, W k → ℝ × ℝ → ℝ}
    {C : ℝ≥0∞}
    (hfg : ∀ k w p, p ∈ Ω → Tendsto (fun i => f i k w p) l (𝓝 (g k w p)))
    (hC : ∀ᶠ i in l, ∑ k ∈ s, ⨆ w, zSemi α Ω (f i k w) ≤ C) :
    ∑ k ∈ s, ⨆ w, zSemi α Ω (g k w) ≤ C := by
  classical
  let f' := fun i k w p => if p ∈ Ω then f i k w p else 0
  let g' := fun k w p => if p ∈ Ω then g k w p else 0
  have hfEq (i : ι) (k : κ) (w : W k) : zSemi α Ω (f' i k w) = zSemi α Ω (f i k w) :=
    C3Ab3Full.zSemi_congr (fun p hp => by simp [f',hp])
  have hgEq (k : κ) (w : W k) : zSemi α Ω (g' k w) = zSemi α Ω (g k w) :=
    C3Ab3Full.zSemi_congr (fun p hp => by simp [g',hp])
  have hlimit : ∀ k w p, Tendsto (fun i => f' i k w p) l (𝓝 (g' k w p)) := by
    intro k w p
    by_cases hp : p ∈ Ω
    · simpa only [f',g',ite_eq_left hp] using hfg k w p hp
    · simp only [f',g',ite_eq_right hp]
      exact tendsto_const_nhds
  have hbound : ∀ᶠ i in l, ∑ k ∈ s, ⨆ w, zSemi α Ω (f' i k w) ≤ C := by
    filter_upwards [hC] with i hi
    simpa only [hfEq] using hi
  have hout := zSemi_sum_iSup_le_of_tendsto s hlimit hbound
  simpa only [hgEq] using hout

end CriticalCollapse.Znorm186
