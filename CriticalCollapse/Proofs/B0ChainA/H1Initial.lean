module

public import CriticalCollapse.Proofs.B0ChainA.H1Prefix
public import CriticalCollapse.Proofs.B0ChainA.FrozenRegions
public import CriticalCollapse.Proofs.B0ChainA.StationaryRows

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set Filter Topology B0 B0x287 Elem

/-- Graph node B0-HYP51#h1-threshold (BRANCH-ZERO L.140,L.284): the
source ansatz and full A1 energy give the actual REG41 initial cone value a
uniform logarithmic error. Only finite prefixes are integrated; the limit is
taken for the REG41 scalar, so no ansatz/error extension is assumed. The
constant is fixed before the initial cone and all fields. -/
theorem h1_initial_from_prefixes (n : ℕ) (hn : 4 ≤ n) (Λ C : ℝ)
    (hΛ : Λ < 0) (hC : 0 < C) :
    ∃ C0 > 0, ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ 1 →
    ∀ φ φV φa : ℝ × ℝ → ℝ,
      let RV := toUV n '' B0.regionII n Λ uIn
      let D := RV ∪ coneC0minus uIn
      let ψ : ℝ × ℝ → ℝ := fun p => φV p-φa (p.1,-|p.2|^(2*n))
      ContinuousOn φ D → EqOn φ φV RV →
      ContDiffOn ℝ 1 ψ RV → ψ (uIn,b0VC n Λ uIn) = 0 →
      (∀ p ∈ B0.regionII n Λ uIn,
        |φa p-(-b0c n*Real.log (-p.1)+2*b0c n*Real.log 2)| ≤
          C*|p.1|^(2-b0alpha n)) →
      (∀ p ∈ RV,
        let E := regionIIRect n (b0c n) Λ uIn p.1 p.2
        let ψV := partialV E ψ
        (∫ W in b0VC n Λ p.1..p.2, ψV (p.1,W)^2) +
          (∫ u in p.1..uCurve (b0c n) Λ (-|p.2|^(2*n)),
            ∫ W in b0VC n Λ u..p.2, |u|⁻¹*ψV (u,W)^2) ≤
          |p.1|^(2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2))) →
      |φ (uIn,0)+b0c n*Real.log (-uIn)| ≤ C0 := by
  let M := b0K n Λ^(1/(2*(n : ℝ)))
  let C0 := 2*b0c n*|Real.log 2|+C+(1+M)/2
  have hc := b0Par_c_pos n hn
  have hM : 0 ≤ M := Real.rpow_nonneg (b0K_pos n hΛ).le _
  have hC0 : 0 < C0 := by dsimp only [C0]; positivity
  refine ⟨C0,hC0,?_⟩
  intro uIn huIn hU φ φV φa
  dsimp only
  intro hφ he hψ hzero ha hEnergy
  let RV := toUV n '' B0.regionII n Λ uIn
  let ψ : ℝ × ℝ → ℝ := fun p => φV p-φa (p.1,-|p.2|^(2*n))
  have hF := hyp51_frozen_chart hn Λ uIn
  have hψ' : ContDiffOn ℝ 1 ψ (regionIIV n (b0c n) Λ uIn) := by
    rw [← hF.1]
    exact hψ
  have hzero' : ψ (uIn,coordV n (vCurve (b0c n) Λ uIn)) = 0 := by
    rw [← hF.2 uIn]
    exact hzero
  have hEnergy' := h1_initial_ray_energy hn hΛ huIn hU hψ' hzero' (fun V hV => by
    have hp : (uIn,V) ∈ RV := (reg41_region_iff (by omega) hΛ).2
      ⟨le_rfl,huIn,(by simpa only [hF.2 uIn] using hV.1.le),hV.2⟩
    simpa only [hF.2] using hEnergy (uIn,V) hp)
  have hb : ∀ V ∈ Ioo (b0VC n Λ uIn) 0,
      |φ (uIn,V)+b0c n*Real.log (-uIn)| ≤ C0 := by
    intro V hV
    have hp : (uIn,V) ∈ RV :=
      (reg41_region_iff (by omega) hΛ).2 ⟨le_rfl,huIn,hV.1.le,hV.2⟩
    have hpf : (uIn,V) ∈ regionIIV n (b0c n) Λ uIn := hF.1 ▸ hp
    have hpPaper : (uIn,-|V|^(2*n)) ∈ B0.regionII n Λ uIn := by
      rw [hyp51_frozen_region hn]
      obtain ⟨q,hq,hqEq⟩ := hpf
      have hf := congrArg Prod.fst hqEq
      have hs := congrArg Prod.snd hqEq
      have hi := SmallB151.negPow_coordV (by omega : 1 ≤ n) hq.2.2.2.le
      rw [show coordV n q.2 = V from hs] at hi
      have hq' : q = (uIn,-|V|^(2*n)) := Prod.ext hf hi.symm
      rwa [← hq']
    have hA := ha _ hpPaper
    have hpow : |uIn|^(2-b0alpha n) ≤ (1 : ℝ) :=
      Real.rpow_le_one (abs_nonneg _) hU (b0Par_two_sub_alpha n hn).2.1.le
    have hA' : |φa (uIn,-|V|^(2*n))-(-b0c n*Real.log (-uIn)+2*b0c n*Real.log 2)| ≤ C :=
      hA.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hC.le)
    have hψB := hEnergy' V (by simpa only [← hF.2 uIn] using hV)
    have hLen := h1_matchingLength (n := n) hΛ hU
    have hψB' : |ψ (uIn,V)| ≤ (1+M)/2 := by
      rw [← hF.2 uIn] at hψB
      dsimp only [M]
      linarith
    have hsum := abs_add_le
      (φa (uIn,-|V|^(2*n))-(-b0c n*Real.log (-uIn)+2*b0c n*Real.log 2))
      (2*b0c n*Real.log 2)
    have he' : φa (uIn,-|V|^(2*n))-(-b0c n*Real.log (-uIn)+2*b0c n*Real.log 2)+
      2*b0c n*Real.log 2 = φa (uIn,-|V|^(2*n))+b0c n*Real.log (-uIn) := by ring
    rw [he',abs_mul,abs_of_pos (mul_pos (by norm_num) hc)] at hsum
    have hsum' := abs_add_le (φa (uIn,-|V|^(2*n))+b0c n*Real.log (-uIn)) (ψ (uIn,V))
    have he'' : φa (uIn,-|V|^(2*n))+b0c n*Real.log (-uIn)+ψ (uIn,V) =
      φV (uIn,V)+b0c n*Real.log (-uIn) := by dsimp only [ψ]; ring
    rw [he'',← he hp] at hsum'
    dsimp only [C0]
    linarith
  have ht := (hyp51_slice_tendsto (by omega : 1 ≤ n) hΛ
    (show uIn ∈ Ico uIn 0 from ⟨le_rfl,huIn⟩) hφ).add_const (b0c n*Real.log (-uIn))
  apply le_of_tendsto ht.abs
  filter_upwards [(eventually_gt_nhds (b0Vchart_neg (b0vC_neg n hΛ huIn))).filter_mono
    nhdsWithin_le_nhds,self_mem_nhdsWithin] with V hV hV0
  exact hb V ⟨hV,hV0⟩

end CriticalCollapse.B0ChainA
