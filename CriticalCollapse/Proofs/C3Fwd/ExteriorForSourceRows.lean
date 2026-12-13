module

public import CriticalCollapse.Proofs.C3Fwd.ExteriorFourthJet
public import CriticalCollapse.Proofs.B0ChainC.BackgroundSource

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set B0 Elem B0.Hyp51

/-- H4-AREA exterior regularity on specified physical fields
(H4-CHECK L227–246). The source exterior estimates and the radius
comparison give C4 regularity of each outgoing scalar trace. -/
theorem h4Area_exteriorFourth_for_source_rows
    {n : ℕ} (hn : 4 ≤ n) {Λ uIn V0 C κ : ℝ} (huIn : uIn < 0) (hV0 : 0 < V0)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ)
    (hPos : ∀ p ∈ regionExt uIn V0, r (p.1,0) ≤ r p ∧ |p.1|/2 ≤ r (p.1,0))
    (hRows :
    (∀ p ∈ regionExt uIn V0,
        C⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C * |Real.log (-p.1)| ∧
        C⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) φ p| ∧
        |partialU (regionExt uIn V0) φ p| ≤ C * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] φ) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) φ))) p| ≤
              C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ∧
        |partialU (regionExt uIn V0) r p + 1 / 2| ≤
          C * |p.1| ^ (b0c n ^ (2 : ℕ) + 1) ∧
        |partialV (regionExt uIn V0) r p - κ / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| ≤
          C * (|κ / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
          C * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1) + 1)) ∧
        |partialU (regionExt uIn V0) r p| ≤ C ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
              C * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        C⁻¹ * |p.1| ^ (b0c n ^ (2 : ℕ)) ≤ Ω p ∧ Ω p ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ)) ∧
        |partialU (regionExt uIn V0) Ω p| ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ) - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (Ω q))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (Ω q))))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)))) :
    ∀ u ∈ Ico uIn 0, ContDiffOn ℝ 4 (fun V => φ (u,V)) (Icc 0 V0) := by
  let B := max 2 C
  let w := b0c n^2+1
  have hw : w = (2*(n:ℝ)-1)/(2*(n:ℝ))+1 := congrArg (· + 1) (b0c_sq_eq n hn)
  let Q := h4ExteriorRectangle uIn V0 huIn hV0
  have hQ : Q.domain = regionExt uIn V0 := by
    ext p
    simp only [Q,h4ExteriorRectangle,Rectangle.domain,regionExt,mem_prod,mem_Ico,mem_Icc,
      mem_ofPred_eq,and_assoc]
  have hSub : Q.domain ⊆ b0P n uIn V0 := by
    intro p hp
    obtain ⟨hu0,hu1,hv0,hv1⟩ := hQ ▸ hp
    exact ⟨hu0,hu1,(b0Vchart_neg (n := n) hu1).le.trans hv0,hv1⟩
  have hSolQ := Model2.isDoubleNullSolution_mono hSol hSub Q.unique
  rw [← hQ] at hRows hPos
  have hLo (p) (hp : p ∈ Q.domain) : |p.1|/4 ≤ r p := by
    obtain ⟨ha,hb⟩ := hPos p hp
    exact (by linarith [abs_nonneg p.1] : |p.1|/4 ≤ |p.1|/2).trans (hb.trans ha)
  have hR (p) (hp : p ∈ Q.domain) : 0 < r p :=
    (div_pos (abs_pos.mpr hp.1.2.ne) (by norm_num : (0:ℝ)<4)).trans_le (hLo p hp)
  have upper {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ C*x) : y ≤ B*x :=
    hy.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx)
  have hRJ (j : ℕ) (hj : j ≤ 4) (p) (hp : p ∈ Q.domain) :
      |v Q j r p| ≤ B*|p.1|^((j:ℝ)*w+1) :=
    upper (by positivity) ((hRows p hp).2.2.2.2.2.2.2.2.2.1 j hj)
  have hPJ (j : ℕ) (hj : 1 ≤ j) (hk : j ≤ 3) (p) (hp : p ∈ Q.domain) :
      |v Q j φ p| ≤ B*|p.1|^((j:ℝ)*w) :=
    upper (by positivity) ((hRows p hp).2.2.2.2.1 j hj hk)
  have hComm {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f Q.domain) :
      EqOn (partialV Q.domain (partialU Q.domain f))
        (partialU Q.domain (partialV Q.domain f)) Q.domain :=
    fun p hp => Calc.partialV_partialU_comm Q.unique Q.interiorDense hf hp
  have hφM (j : ℕ) (hj : j ≤ 1) (p) (hp : p ∈ Q.domain) :
      |v Q (j+1) (partialU Q.domain φ) p| ≤ B*|p.1|^(((j+1:ℕ):ℝ)*w-1) := by
    have he := Calc.iterate_partialV_congr j
      (hComm (hSolQ.2.2.2.2.1.of_le (by norm_num))) hp
    change v Q (j+1) (partialU Q.domain φ) p =
      v Q j (partialU Q.domain (partialV Q.domain φ)) p at he
    rw [he]
    exact upper (by positivity) (by
      simpa only [v,w,Nat.add_sub_cancel] using (hRows p hp).2.2.2.2.2.1 (j+1) (by omega) (by omega))
  have hrM (j : ℕ) (hj : j ≤ 1) (p) (hp : p ∈ Q.domain) :
      |v Q (j+1) (partialU Q.domain r) p| ≤ B*|p.1|^(((j+1:ℕ):ℝ)*w) := by
    have he := Calc.iterate_partialV_congr j
      (hComm (hSolQ.2.2.2.1.of_le (by norm_num))) hp
    change v Q (j+1) (partialU Q.domain r) p =
      v Q j (partialU Q.domain (partialV Q.domain r)) p at he
    rw [he]
    exact upper (by positivity) (by
      simpa only [v,w,Nat.add_sub_cancel] using (hRows p hp).2.2.2.2.2.2.2.2.2.2.2.1 (j+1) (by omega) (by omega))
  have h4 := h4Ext_explicit_constant_of_rows (Q := Q) hn hw huIn hV0 rfl rfl
    (le_max_left _ _) hSolQ hR hLo
    (fun p hp => by simpa only [v,Function.iterate_zero,id_eq,Nat.cast_zero,zero_mul,zero_add,Real.rpow_one] using
      (le_abs_self (r p)).trans (hRJ 0 (by omega) p hp))
    (fun p hp => by simpa only [Nat.cast_one,one_mul] using hRJ 1 (by omega) p hp)
    (fun p hp => by simpa only [Nat.cast_ofNat] using hRJ 2 (by omega) p hp)
    (fun p hp => by simpa only [Nat.cast_ofNat] using hRJ 3 (by omega) p hp)
    (fun p hp => by simpa only [Nat.cast_ofNat] using hRJ 4 (by omega) p hp)
    (fun p hp => by rw [Real.rpow_neg_one]; exact upper (by positivity) (hRows p hp).2.2.2.1)
    (fun p hp => by simpa only [Nat.zero_add,Nat.cast_one,one_mul] using hφM 0 (by omega) p hp)
    (fun p hp => by simpa only [show (1:ℕ)+1=2 from rfl,Nat.cast_ofNat] using hφM 1 le_rfl p hp)
    (fun p hp => by simpa only [Nat.cast_one,one_mul] using hPJ 1 (by omega) (by omega) p hp)
    (fun p hp => by simpa only [Nat.cast_ofNat] using hPJ 2 (by omega) (by omega) p hp)
    (fun p hp => by simpa only [Nat.cast_ofNat] using hPJ 3 (by omega) (by omega) p hp)
    (fun p hp => by simp only [Real.rpow_zero,mul_one]; exact
      (hRows p hp).2.2.2.2.2.2.2.2.2.2.1.trans (le_max_right _ _))
    (fun p hp => by simpa only [Nat.zero_add,Nat.cast_one,one_mul] using hrM 0 (by omega) p hp)
    (fun p hp => by simpa only [show (1:ℕ)+1=2 from rfl,Nat.cast_ofNat] using hrM 1 le_rfl p hp)
  exact fun u hu => (h4.2.2 u hu).1

end CriticalCollapse.C3Fwd
