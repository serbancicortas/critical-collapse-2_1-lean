module

public import CriticalCollapse.Proofs.NonColl.RealMonomialEnergy

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull RiiX2 Rii283

/-- Graph node L94-AUDIT (L1294-CLOSE §3.4, source L.1632–1675):
the six mixed and square energy rows follow from A1/A2 on the actual
real bootstrap triangle, with a common coefficient fixed first. -/
theorem l94Audit_realEnergyQuadraticRows {c Λ : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0) :
    let m := 1 / (2 * (1 - c ^ 2))
    ∃ C > 0, ∀ uIn u v δ₁ δ₂ : ℝ, (u,v) ∈ regionII c Λ uIn → |u| ≤ 1 →
      ∀ eU eV : ℝ × ℝ → ℝ,
      let lo : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
      let V := l94VChart m v
      let hi : ℝ → ℝ := fun W => uCurve c Λ (inverseVChart m W)
      let S := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect c Λ uIn u v
      let B := fun F : ℝ × ℝ → ℝ => ∫ t in u..hi V, ∫ W in lo t..V, F (t,W)
      let α := alphaC c
      ContinuousOn eU S → ContinuousOn eV S →
      B (fun p => |p.1|⁻¹ * eV p ^ 2) ≤ |u| ^ δ₁ →
      (∀ W ∈ Icc (lo u) V, (∫ t in u..hi W, |t| ^ (c ^ 2) * eU (t,W) ^ 2) ≤ |u| ^ δ₂) →
      B (fun p => |p.1| ^ (c ^ 2 + 1) * |eU p * eV p|) ≤
        C * |u| ^ ((δ₁ + δ₂ + c ^ 2 + 5 - α) / 2) ∧
      B (fun p => |p.1|⁻¹ * |p.2| ^ (2 * m - 1) * |eU p * eV p|) ≤
        C * |u| ^ ((δ₁ + δ₂ + c ^ 2 + 1 + α) / 2) ∧
      B (fun p => |p.1| ^ (c ^ 2) * eV p ^ 2) ≤ C * |u| ^ (δ₁ + c ^ 2 + 1) ∧
      B (fun p => (|p.1| ^ (1 - α) * |p.2| ^ (2 * m - 1) + |p.1| ^ (c ^ 2 + 3 - α)) * |eU p * eV p|) ≤
        C * |u| ^ ((δ₁ + δ₂ + c ^ 2 + 5 - α) / 2) ∧
      B (fun p => |p.1| ^ (2 * c ^ 2) * |eU p * eV p|) ≤
        C * |u| ^ ((δ₁ + δ₂ + 3 * c ^ 2 + 3 - α) / 2) ∧
      B (fun p => (|p.1| ^ (c ^ 2 + 1 - α) * |p.2| ^ (2 * m - 1) + |p.1| ^ (2 * c ^ 2 + 3 - α)) * eU p ^ 2) ≤
        C * |u| ^ (δ₂ + 3 - α + c ^ 2) := by
  intro m
  let q := c ^ 2
  let α := alphaC c
  let β := 2 - α
  let K := Riid288.curveK c Λ ^ (1 - c ^ 2)
  have hK : 0 < K := Real.rpow_pos_of_pos (Riid288.curveK_pos c hΛ) _
  have hq : 3 / 4 ≤ q := hc
  have hq1 : q < 1 := hc1
  have hα : 0 < α := by dsimp [α,alphaC]; positivity
  have hαlo : q ≤ α := by dsimp [q,α,alphaC]; nlinarith [sq_nonneg (c ^ 2)]
  have hαhi : α < 2 := by dsimp [α,alphaC]; nlinarith [mul_pos (sub_pos.mpr hc1) (show 0 < c ^ 2 + 2 by positivity)]
  have hβ : 0 < β := by dsimp [β]; linarith
  have hm : 2 ≤ m := by dsimp [m]; rw [le_div_iff₀ (by linarith)]; linarith
  have hrel : β * (2 * m - 1) = α + q := by
    dsimp [β,α,alphaC,m,q]
    field_simp [sub_ne_zero.mpr (ne_of_gt hc1)]
    ring
  let C₀ := (1 + K) / 2
  let C₁ := (1 + K * K ^ (4 * m - 2)) / 2
  let C₂ := K * K ^ (2 * m - 1)
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity
  let C := 1 + 4 * C₀ + 2 * C₁ + C₂ + K
  have hC : 0 < C := by dsimp [C]; positivity
  have hle₀ : C₀ ≤ C := by dsimp only [C]; linarith
  have hle₁ : C₁ ≤ C := by dsimp only [C]; linarith
  have hle1 : 1 ≤ C := by dsimp only [C]; linarith
  have hle₆ : C₁ + C₀ ≤ C := by dsimp only [C]; linarith
  have hle₁₂ : C₂ + K ≤ C := by dsimp only [C]; linarith
  refine ⟨C,hC,?_⟩
  intro uIn u v δ₁ δ₂ hp hu eU eV lo V hi S B α' heU heV hA1 hA2
  have hX := abs_pos.mpr hp.2.1.ne
  have hneg := (l94Audit_realTriangle hc hc1 hΛ hp).2.2.1
  have hEU := (l94Audit_realIncomingBulk hc hc1 hΛ hp heU hA2).1
  have hA1' : B (fun p => |p.1| ^ (-1 : ℝ) * eV p ^ 2) ≤ 1 * |u| ^ δ₁ := by
    simpa only [Real.rpow_neg_one,one_mul] using hA1
  have up {D X e : ℝ} (hle : D ≤ C) (h : X ≤ D * |u| ^ e) : X ≤ C * |u| ^ e :=
    h.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (abs_nonneg u) e))
  have shrink {D X e f : ℝ} (hD : 0 ≤ D) (h : X ≤ D * |u| ^ e) (he : f ≤ e) : X ≤ D * |u| ^ f :=
    h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hX hu he) hD)
  have J₁ := l94Audit_realMixedMonomial (a := q + 1) (b := 0) hc hc1 hΛ hp heU heV hA1 hA2
    (by norm_num) (by change q ≤ 2 * (q + 1) + 1 + β * (2 * 0); linarith only [hq])
  have J₂ := l94Audit_realMixedMonomial (a := -1) (b := 2 * m - 1) hc hc1 hΛ hp heU heV hA1 hA2
    (by linarith) (by change q ≤ 2 * (-1) + 1 + β * (2 * (2 * m - 1)); nlinarith only [hrel,hq,hαlo])
  have J₄ := l94Audit_realMonomialSquare (a := q) (b := 0) hc hc1 hΛ hp heV hA1'
    (by norm_num) (by change 0 ≤ q + β * 0 - (-1); linarith only [hq])
  have J₆a := l94Audit_realMixedMonomial (a := 1 - α) (b := 2 * m - 1) hc hc1 hΛ hp heU heV hA1 hA2
    (by linarith) (by change q ≤ 2 * (1 - α) + 1 + β * (2 * (2 * m - 1)); nlinarith only [hrel,hq])
  have J₆b := l94Audit_realMixedMonomial (a := q + 3 - α) (b := 0) hc hc1 hΛ hp heU heV hA1 hA2
    (by norm_num) (by change q ≤ 2 * (q + 3 - α) + 1 + β * (2 * 0); linarith only [hq,hαhi])
  have J₁₁ := l94Audit_realMixedMonomial (a := 2 * q) (b := 0) hc hc1 hΛ hp heU heV hA1 hA2
    (by norm_num) (by change q ≤ 2 * (2 * q) + 1 + β * (2 * 0); linarith only [hq])
  have J₁₂a := l94Audit_realMonomialSquare (a := q + 1 - α) (b := 2 * m - 1) hc hc1 hΛ hp heU hEU
    (by linarith) (by change 0 ≤ q + 1 - α + β * (2 * m - 1) - q; nlinarith only [hrel,hq])
  have J₁₂b := l94Audit_realMonomialSquare (a := 2 * q + 3 - α) (b := 0) hc hc1 hΛ hp heU hEU
    (by norm_num) (by change 0 ≤ 2 * q + 3 - α + β * 0 - q; linarith only [hq,hαhi])
  simp only [Real.rpow_zero,mul_one,one_mul,Real.rpow_neg_one] at J₁ J₂ J₄ J₆b J₁₁ J₁₂b
  have H₁ : B (fun p => |p.1| ^ (q + 1) * |eU p * eV p|) ≤ C₀ * |u| ^ ((δ₁ + δ₂ + q + 5 - α) / 2) := by
    convert J₁ using 1 <;> simp only [C₀,K,β,q,α,mul_zero,zero_mul,add_zero,zero_add,Real.rpow_zero,mul_one,one_mul] <;> ring
  have H₂ : B (fun p => |p.1|⁻¹ * |p.2| ^ (2 * m - 1) * |eU p * eV p|) ≤ C₁ * |u| ^ ((δ₁ + δ₂ + q + 1 + α) / 2) := by
    change B (fun p => |p.1|⁻¹ * |p.2| ^ (2 * m - 1) * |eU p * eV p|) ≤ (1 + K * K ^ (2 * (2 * m - 1))) / 2 *
      |u| ^ ((δ₁ + δ₂ + β + 2 * (-1) + 1 + β * (2 * (2 * m - 1)) - q) / 2) at J₂
    have he : (δ₁ + δ₂ + β + 2 * (-1) + 1 + β * (2 * (2 * m - 1)) - q) / 2 =
        (δ₁ + δ₂ + q + 1 + α) / 2 := by dsimp [β]; nlinarith only [hrel]
    rw [he,show 2 * (2 * m - 1) = 4 * m - 2 by ring] at J₂
    exact J₂
  have H₄ : B (fun p => |p.1| ^ q * eV p ^ 2) ≤ 1 * |u| ^ (δ₁ + q + 1) := by
    convert J₄ using 1 <;> simp only [β,q,α,mul_zero,zero_mul,add_zero,zero_add,Real.rpow_zero,mul_one,one_mul] <;> ring
  have H₆a : B (fun p => |p.1| ^ (1 - α) * |p.2| ^ (2 * m - 1) * |eU p * eV p|) ≤
      C₁ * |u| ^ ((δ₁ + δ₂ + q + 5 - α) / 2) := by
    change B (fun p => |p.1| ^ (1 - α) * |p.2| ^ (2 * m - 1) * |eU p * eV p|) ≤ (1 + K * K ^ (2 * (2 * m - 1))) / 2 *
      |u| ^ ((δ₁ + δ₂ + β + 2 * (1 - α) + 1 + β * (2 * (2 * m - 1)) - q) / 2) at J₆a
    have he : (δ₁ + δ₂ + β + 2 * (1 - α) + 1 + β * (2 * (2 * m - 1)) - q) / 2 =
        (δ₁ + δ₂ + q + 5 - α) / 2 := by dsimp [β]; nlinarith only [hrel]
    rw [he,show 2 * (2 * m - 1) = 4 * m - 2 by ring] at J₆a
    exact J₆a
  have H₆b : B (fun p => |p.1| ^ (q + 3 - α) * |eU p * eV p|) ≤
      C₀ * |u| ^ ((δ₁ + δ₂ + q + 5 - α) / 2) := by
    have H : B (fun p => |p.1| ^ (q + 3 - α) * |eU p * eV p|) ≤
        C₀ * |u| ^ ((δ₁ + δ₂ + q + 9 - 3 * α) / 2) := by
      convert J₆b using 1 <;> simp only [C₀,K,β,q,α,mul_zero,zero_mul,add_zero,zero_add,Real.rpow_zero,mul_one,one_mul] <;> ring
    exact shrink hC₀.le H (by linarith only [hαhi])
  have H₁₁ : B (fun p => |p.1| ^ (2 * q) * |eU p *eV p|) ≤
      C₀ * |u| ^ ((δ₁ + δ₂ + 3 * q + 3 - α) / 2) := by
    convert J₁₁ using 1 <;> simp only [C₀,K,β,q,α,mul_zero,zero_mul,add_zero,zero_add,Real.rpow_zero,mul_one,one_mul] <;> ring
  have H₁₂a : B (fun p => |p.1| ^ (q + 1 - α) * |p.2| ^ (2 * m - 1) * eU p ^ 2) ≤
      C₂ * |u| ^ (δ₂ + 3 - α + q) := by
    change B (fun p => |p.1| ^ (q + 1 - α) * |p.2| ^ (2 * m - 1) * eU p ^ 2) ≤ C₂ * |u| ^ (δ₂ + β + (q + 1 - α) + β * (2 * m - 1) - q) at J₁₂a
    have he : δ₂ + β + (q + 1 - α) + β * (2 * m - 1) - q = δ₂ + 3 - α + q := by
      dsimp [β]
      nlinarith only [hrel]
    rwa [he] at J₁₂a
  have H₁₂b : B (fun p => |p.1| ^ (2 * q + 3 - α) * eU p ^ 2) ≤
      K * |u| ^ (δ₂ + 3 - α + q) := by
    change B (fun p => |p.1| ^ (2 * q + 3 - α) * eU p ^ 2) ≤ K * |u| ^ (δ₂ + β + (2 * q + 3 - α) + β * 0 - q) at J₁₂b
    apply shrink hK.le J₁₂b
    dsimp only [β]
    linarith only [hαhi]
  have pair {a b d : ℝ} {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f S) :
      B (fun p => (|p.1| ^ a * |p.2| ^ b + |p.1| ^ d) * f p) =
        B (fun p => |p.1| ^ a * |p.2| ^ b * f p) + B (fun p => |p.1| ^ d * f p) := by
    have h₁ : ContinuousOn (fun p : ℝ × ℝ => |p.1| ^ a * |p.2| ^ b * f p) S :=
      ((Bulk.power_fst_continuous (fun p h => (hneg p h).1) a).mul
        (Bulk.power_snd_continuous (fun p h => (hneg p h).2) b)).mul hf
    have h₂ : ContinuousOn (fun p : ℝ × ℝ => |p.1| ^ d * f p) S :=
      (Bulk.power_fst_continuous (fun p h => (hneg p h).1) d).mul hf
    have hcgr := l94Audit_realBulkCongr hc hc1 hΛ hp
      (f := fun p => (|p.1| ^ a * |p.2| ^ b + |p.1| ^ d) * f p)
      (g := fun p => |p.1| ^ a * |p.2| ^ b * f p + |p.1| ^ d * f p) (fun p hp => add_mul _ _ _)
    exact hcgr.trans (l94Audit_realBulkAdd hc hc1 hΛ hp h₁ h₂)
  have H₆ := add_le_add H₆a H₆b
  have H₁₂ := add_le_add H₁₂a H₁₂b
  have P₆ := pair (a := 1 - α) (b := 2 * m - 1) (d := q + 3 - α)
    (f := fun p => |eU p * eV p|) (heU.mul heV).abs
  rw [← P₆] at H₆
  have P₁₂ := pair (a := q + 1 - α) (b := 2 * m - 1) (d := 2 * q + 3 - α)
    (f := fun p => eU p ^ 2) (heU.pow 2)
  rw [← P₁₂] at H₁₂
  rw [← add_mul] at H₆ H₁₂
  exact ⟨up hle₀ H₁,up hle₁ H₂,up hle1 H₄,up hle₆ H₆,up hle₀ H₁₁,up hle₁₂ H₁₂⟩

end CriticalCollapse.NonColl
