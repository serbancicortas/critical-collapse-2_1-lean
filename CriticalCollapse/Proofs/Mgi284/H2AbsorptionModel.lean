module

public import CriticalCollapse.Proofs.Mgi284.H2SliceEnergy
public import CriticalCollapse.Proofs.Mgi284.Algebra

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#absorption`, MASS-GAP L518–523: actual model energy
finiteness and absorption from the node-contract inequalities on all subtruncations. -/
theorem mgH2Absorption_model {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩)
    {I0 : ℝ}
    (htrunc : ∀ p ∈ mgH2TruncationFamily (uB D r u₀) (uB D r u₁) r₁ (generatorEndTime D r u₀ a),
      mgH2TruncationEnergy (bondiImage D r a) (bondiW D r φ a) (bondiGamBar D r a)
        (uB D r u₀) (fun s label => generatorRadius hd hDp hv hu s label) p.1 p.2 ≤
      I0 + (21 / 1000000 : ℝ) * mgH2SupEnergySq (bondiImage D r a) (bondiW D r φ a) (bondiGamBar D r a)
        (uB D r u₀) (fun s label => generatorRadius hd hDp hv hu s label)
        (mgH2TruncationFamily (uB D r u₀) (uB D r u₁) r₁ (generatorEndTime D r u₀ a))) :
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let s0 := uB D r u₀
    let s1 := uB D r u₁
    let rad := fun s label => generatorRadius hd hDp hv hu s label
    let K := mgH2TruncationFamily s0 s1 r₁ (generatorEndTime D r u₀ a)
    let E2 := mgH2SupEnergySq U w gb s0 rad K
    BddAbove ((fun p : ℝ × ℝ => mgH2TruncationEnergy U w gb s0 rad p.1 p.2) '' K) ∧
    E2 ≤ (1 - (21 / 1000000 : ℝ))⁻¹ * I0 ∧
    (1 - (21 / 1000000 : ℝ))⁻¹ * I0 ≤ (10001 / 10000 : ℝ) * I0 := by
  dsimp only
  have hf := mgH2_supEnergy_finite_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v
  have hn := (mgH2_slice_le_supEnergy_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v).1
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hs01 := (uB_strictMono hd hDp hΛ ha.le).monotoneOn
    ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans h01,h1a.le⟩ h01
  have hV0 := sliceInverse_spec hd hDp hv hu
    (show (0 : ℝ) ∈ Icc 0 (r (u₀,a)) from ⟨le_rfl,hr₁.1.le.trans hr₁.2⟩)
  have he0 : uB D r u₀ ≤ generatorEndTime D r u₀ a 0 :=
    (uB_strictMono hd hDp hΛ ha.le).monotoneOn ⟨hu.1,hu.2.le⟩
      ⟨hu.1.trans hV0.1.1,hV0.1.2⟩ hV0.1.1
  have hne := mgH2TruncationFamily_nonempty hs01 hr₁.1.le he0
  have hs := csSup_le (hne.image (fun p => mgH2TruncationEnergy (bondiImage D r a)
    (bondiW D r φ a) (bondiGamBar D r a) (uB D r u₀)
    (fun s label => generatorRadius hd hDp hv hu s label) p.1 p.2))
    (fun _ he => by obtain ⟨p,hp,rfl⟩ := he; exact htrunc p hp)
  have hab := mgH2Absorption_explicit (E := Real.sqrt _) (by rwa [Real.sq_sqrt hn])
  rw [Real.sq_sqrt hn] at hab
  exact ⟨hf,hab⟩

/-- Graph node `MG-H2#absorption`, MASS-GAP L522–523: complete abstract
supremum export, including the 1.0001 comparison. The initial energy is nonnegative;
this repairs the incomplete run-1 sup helper flagged in. -/
theorem mgH2Absorption_sup_complete {S : Set ℝ} {I : ℝ}
    (hS : S.Nonempty)
    (h : ∀ e ∈ S, e ≤ I + (21 / 1000000 : ℝ) * sSup S) (hI : 0 ≤ I) :
    sSup S ≤ (1 - (21 / 1000000 : ℝ))⁻¹ * I ∧
    (1 - (21 / 1000000 : ℝ))⁻¹ * I ≤ (10001 / 10000 : ℝ) * I := by
  exact ⟨mgH2Absorption_sup hS h, mul_le_mul_of_nonneg_right (by norm_num) hI⟩

end CriticalCollapse.Mgi284
