module

public import CriticalCollapse.Proofs.RiiEps.Weights

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 1. -/
private theorem scalar_row_0 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-1 + n) ∧ (-1 + n)-1/2 ≤ 1*(2*n-1) ∧
      h*(1-((-1 + n)-1/2)/(2*n-1))-(-1/2) ≤ radialCost n 1 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-1 + n)-1/2 = (5 + (2*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (5 + (2*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 1*(2*n-1)-((-1 + n)-1/2) = (9 + (2*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (9 + (2*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 1-((3-1/(2*n))*(1-((-1 + n)-1/2)/(2*n-1))-(-1/2)) = 0/1 := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ 0/1 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 2. -/
private theorem scalar_row_1 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-2 + n) ∧ (-2 + n)-1/2 ≤ 2*(2*n-1) ∧
      h*(2-((-2 + n)-1/2)/(2*n-1))-(-1/2) ≤ radialCost n 2 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-2 + n)-1/2 = (3 + (2*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (3 + (2*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 2*(2*n-1)-((-2 + n)-1/2) = (25 + (6*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (25 + (6*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 2-((3-1/(2*n))*(2-((-2 + n)-1/2)/(2*n-1))-(-1/2)) = 0/1 := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ 0/1 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 3. -/
private theorem scalar_row_2 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-1 + n + (-1*n*(1/h))) ∧ (-1 + n + (-1*n*(1/h)))-1/2 ≤ 3*(2*n-1) ∧
      h*(3-((-1 + n + (-1*n*(1/h)))-1/2)/(2*n-1))-(1 + a + h) ≤ radialCost n 2 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-1 + n + (-1*n*(1/(3-1/(2*n)))))-1/2 = (51 + (8*((n-4)^2)) + (44*(n-4)))/(-2 + (12*n)) := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (51 + (8*((n-4)^2)) + (44*(n-4)))/(-2 + (12*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 3*(2*n-1)-((-1 + n + (-1*n*(1/(3-1/(2*n)))))-1/2) = (915 + (64*((n-4)^2)) + (484*(n-4)))/(-2 + (12*n)) := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (915 + (64*((n-4)^2)) + (484*(n-4)))/(-2 + (12*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 2-((3-1/(2*n))*(3-((-1 + n + (-1*n*(1/(3-1/(2*n)))))-1/2)/(2*n-1))-(1 + (1-1/(2*n)) + (3-1/(2*n)))) = (31 + (8*(n-4)))/(-2 + (4*n)) := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (31 + (8*(n-4)))/(-2 + (4*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 4. -/
private theorem scalar_row_3 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-2 + (2*n)) ∧ (-2 + (2*n))-1/2 ≤ 3*(2*n-1) ∧
      h*(3-((-2 + (2*n))-1/2)/(2*n-1))-(1 + a) ≤ radialCost n 2 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-2 + (2*n))-1/2 = (11 + (4*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (11 + (4*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 3*(2*n-1)-((-2 + (2*n))-1/2) = (31 + (8*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (31 + (8*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 2-((3-1/(2*n))*(3-((-2 + (2*n))-1/2)/(2*n-1))-(1 + (1-1/(2*n)))) = (8 + (2*(n-4)))/(-1 + (2*n)) := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (8 + (2*(n-4)))/(-1 + (2*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 5. -/
private theorem scalar_row_4 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-1 + n) ∧ (-1 + n)-1/2 ≤ 3*(2*n-1) ∧
      h*(3-((-1 + n)-1/2)/(2*n-1))-((5/2) + (2*a)) ≤ radialCost n 2 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-1 + n)-1/2 = (5 + (2*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (5 + (2*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 3*(2*n-1)-((-1 + n)-1/2) = (37 + (10*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (37 + (10*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 2-((3-1/(2*n))*(3-((-1 + n)-1/2)/(2*n-1))-((5/2) + (2*(1-1/(2*n))))) = (16 + (4*(n-4)))/(-1 + (2*n)) := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (16 + (4*(n-4)))/(-1 + (2*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 6. -/
private theorem scalar_row_5 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-2 + (2*n) + (-1*n*(1/h))) ∧ (-2 + (2*n) + (-1*n*(1/h)))-1/2 ≤ 3*(2*n-1) ∧
      h*(3-((-2 + (2*n) + (-1*n*(1/h)))-1/2)/(2*n-1))-((-1/2) + h) ≤ radialCost n 2 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-2 + (2*n) + (-1*n*(1/(3-1/(2*n)))))-1/2 = (189 + (20*((n-4)^2)) + (126*(n-4)))/(-2 + (12*n)) := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (189 + (20*((n-4)^2)) + (126*(n-4)))/(-2 + (12*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 3*(2*n-1)-((-2 + (2*n) + (-1*n*(1/(3-1/(2*n)))))-1/2) = (777 + (52*((n-4)^2)) + (402*(n-4)))/(-2 + (12*n)) := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (777 + (52*((n-4)^2)) + (402*(n-4)))/(-2 + (12*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 2-((3-1/(2*n))*(3-((-2 + (2*n) + (-1*n*(1/(3-1/(2*n)))))-1/2)/(2*n-1))-((-1/2) + (3-1/(2*n)))) = (15 + (4*(n-4)))/(-2 + (4*n)) := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (15 + (4*(n-4)))/(-2 + (4*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 7. -/
private theorem scalar_row_6 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-3 + (3*n)) ∧ (-3 + (3*n))-1/2 ≤ 3*(2*n-1) ∧
      h*(3-((-3 + (3*n))-1/2)/(2*n-1))-(-1/2) ≤ radialCost n 2 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-3 + (3*n))-1/2 = (17 + (6*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (17 + (6*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 3*(2*n-1)-((-3 + (3*n))-1/2) = (25 + (6*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (25 + (6*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 2-((3-1/(2*n))*(3-((-3 + (3*n))-1/2)/(2*n-1))-(-1/2)) = 0/1 := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ 0/1 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 8. -/
private theorem scalar_row_7 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-3 + n) ∧ (-3 + n)-1/2 ≤ 3*(2*n-1) ∧
      h*(3-((-3 + n)-1/2)/(2*n-1))-(-1/2) ≤ radialCost n 3 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-3 + n)-1/2 = (1 + (2*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (1 + (2*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 3*(2*n-1)-((-3 + n)-1/2) = (41 + (10*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (41 + (10*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 3-((3-1/(2*n))*(3-((-3 + n)-1/2)/(2*n-1))-(-1/2)) = 0/1 := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ 0/1 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 9. -/
private theorem scalar_row_8 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-2 + n + (-1*n*(1/h))) ∧ (-2 + n + (-1*n*(1/h)))-1/2 ≤ 3*(2*n-1) ∧
      h*(3-((-2 + n + (-1*n*(1/h)))-1/2)/(2*n-1))-(1 + a) ≤ radialCost n 3 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-2 + n + (-1*n*(1/(3-1/(2*n)))))-1/2 = (5 + (8*((n-4)^2)) + (32*(n-4)))/(-2 + (12*n)) := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (5 + (8*((n-4)^2)) + (32*(n-4)))/(-2 + (12*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 3*(2*n-1)-((-2 + n + (-1*n*(1/(3-1/(2*n)))))-1/2) = (961 + (64*((n-4)^2)) + (496*(n-4)))/(-2 + (12*n)) := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (961 + (64*((n-4)^2)) + (496*(n-4)))/(-2 + (12*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 3-((3-1/(2*n))*(3-((-2 + n + (-1*n*(1/(3-1/(2*n)))))-1/2)/(2*n-1))-(1 + (1-1/(2*n)))) = (31 + (8*(n-4)))/(-2 + (4*n)) := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (31 + (8*(n-4)))/(-2 + (4*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 10. -/
private theorem scalar_row_9 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-1 + n + (-1*n*(1/h))) ∧ (-1 + n + (-1*n*(1/h)))-1/2 ≤ 4*(2*n-1) ∧
      h*(4-((-1 + n + (-1*n*(1/h)))-1/2)/(2*n-1))-(2 + h + (2*a)) ≤ radialCost n 3 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-1 + n + (-1*n*(1/(3-1/(2*n)))))-1/2 = (51 + (8*((n-4)^2)) + (44*(n-4)))/(-2 + (12*n)) := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (51 + (8*((n-4)^2)) + (44*(n-4)))/(-2 + (12*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 4*(2*n-1)-((-1 + n + (-1*n*(1/(3-1/(2*n)))))-1/2) = (1237 + (88*((n-4)^2)) + (660*(n-4)))/(-2 + (12*n)) := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (1237 + (88*((n-4)^2)) + (660*(n-4)))/(-2 + (12*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 3-((3-1/(2*n))*(4-((-1 + n + (-1*n*(1/(3-1/(2*n)))))-1/2)/(2*n-1))-(2 + (3-1/(2*n)) + (2*(1-1/(2*n))))) = (63 + (16*(n-4)))/(-2 + (4*n)) := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (63 + (16*(n-4)))/(-2 + (4*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 11. -/
private theorem scalar_row_10 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-2 + (2*n)) ∧ (-2 + (2*n))-1/2 ≤ 4*(2*n-1) ∧
      h*(4-((-2 + (2*n))-1/2)/(2*n-1))-(2 + (2*a)) ≤ radialCost n 3 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-2 + (2*n))-1/2 = (11 + (4*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (11 + (4*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 4*(2*n-1)-((-2 + (2*n))-1/2) = (45 + (12*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (45 + (12*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 3-((3-1/(2*n))*(4-((-2 + (2*n))-1/2)/(2*n-1))-(2 + (2*(1-1/(2*n))))) = (24 + (6*(n-4)))/(-1 + (2*n)) := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (24 + (6*(n-4)))/(-1 + (2*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 12. -/
private theorem scalar_row_11 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-2 + n) ∧ (-2 + n)-1/2 ≤ 4*(2*n-1) ∧
      h*(4-((-2 + n)-1/2)/(2*n-1))-((5/2) + (2*a)) ≤ radialCost n 3 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-2 + n)-1/2 = (3 + (2*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (3 + (2*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 4*(2*n-1)-((-2 + n)-1/2) = (53 + (14*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (53 + (14*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 3-((3-1/(2*n))*(4-((-2 + n)-1/2)/(2*n-1))-((5/2) + (2*(1-1/(2*n))))) = (16 + (4*(n-4)))/(-1 + (2*n)) := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (16 + (4*(n-4)))/(-1 + (2*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 13. -/
private theorem scalar_row_12 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-3 + (2*n) + (-1*n*(1/h))) ∧ (-3 + (2*n) + (-1*n*(1/h)))-1/2 ≤ 4*(2*n-1) ∧
      h*(4-((-3 + (2*n) + (-1*n*(1/h)))-1/2)/(2*n-1))-((-1/2) + h) ≤ radialCost n 3 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-3 + (2*n) + (-1*n*(1/(3-1/(2*n)))))-1/2 = (143 + (20*((n-4)^2)) + (114*(n-4)))/(-2 + (12*n)) := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (143 + (20*((n-4)^2)) + (114*(n-4)))/(-2 + (12*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 4*(2*n-1)-((-3 + (2*n) + (-1*n*(1/(3-1/(2*n)))))-1/2) = (1145 + (76*((n-4)^2)) + (590*(n-4)))/(-2 + (12*n)) := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (1145 + (76*((n-4)^2)) + (590*(n-4)))/(-2 + (12*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 3-((3-1/(2*n))*(4-((-3 + (2*n) + (-1*n*(1/(3-1/(2*n)))))-1/2)/(2*n-1))-((-1/2) + (3-1/(2*n)))) = (15 + (4*(n-4)))/(-2 + (4*n)) := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (15 + (4*(n-4)))/(-2 + (4*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 14. -/
private theorem scalar_row_13 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-4 + (3*n)) ∧ (-4 + (3*n))-1/2 ≤ 4*(2*n-1) ∧
      h*(4-((-4 + (3*n))-1/2)/(2*n-1))-(-1/2) ≤ radialCost n 3 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-4 + (3*n))-1/2 = (15 + (6*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (15 + (6*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 4*(2*n-1)-((-4 + (3*n))-1/2) = (41 + (10*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (41 + (10*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 3-((3-1/(2*n))*(4-((-4 + (3*n))-1/2)/(2*n-1))-(-1/2)) = 0/1 := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ 0/1 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 15. -/
private theorem scalar_row_14 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-2 + n + (-1*n*(1/h))) ∧ (-2 + n + (-1*n*(1/h)))-1/2 ≤ 4*(2*n-1) ∧
      h*(4-((-2 + n + (-1*n*(1/h)))-1/2)/(2*n-1))-(1 + a + h) ≤ radialCost n 3 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-2 + n + (-1*n*(1/(3-1/(2*n)))))-1/2 = (5 + (8*((n-4)^2)) + (32*(n-4)))/(-2 + (12*n)) := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (5 + (8*((n-4)^2)) + (32*(n-4)))/(-2 + (12*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 4*(2*n-1)-((-2 + n + (-1*n*(1/(3-1/(2*n)))))-1/2) = (1283 + (88*((n-4)^2)) + (672*(n-4)))/(-2 + (12*n)) := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (1283 + (88*((n-4)^2)) + (672*(n-4)))/(-2 + (12*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 3-((3-1/(2*n))*(4-((-2 + n + (-1*n*(1/(3-1/(2*n)))))-1/2)/(2*n-1))-(1 + (1-1/(2*n)) + (3-1/(2*n)))) = (31 + (8*(n-4)))/(-2 + (4*n)) := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (31 + (8*(n-4)))/(-2 + (4*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 16. -/
private theorem scalar_row_15 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-3 + (2*n)) ∧ (-3 + (2*n))-1/2 ≤ 4*(2*n-1) ∧
      h*(4-((-3 + (2*n))-1/2)/(2*n-1))-(1 + a) ≤ radialCost n 3 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-3 + (2*n))-1/2 = (9 + (4*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (9 + (4*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 4*(2*n-1)-((-3 + (2*n))-1/2) = (47 + (12*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (47 + (12*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 3-((3-1/(2*n))*(4-((-3 + (2*n))-1/2)/(2*n-1))-(1 + (1-1/(2*n)))) = (8 + (2*(n-4)))/(-1 + (2*n)) := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (8 + (2*(n-4)))/(-1 + (2*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 17. -/
private theorem scalar_row_16 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-1 + n) ∧ (-1 + n)-1/2 ≤ 4*(2*n-1) ∧
      h*(4-((-1 + n)-1/2)/(2*n-1))-((7/2) + (3*a)) ≤ radialCost n 3 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-1 + n)-1/2 = (5 + (2*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (5 + (2*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 4*(2*n-1)-((-1 + n)-1/2) = (51 + (14*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (51 + (14*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 3-((3-1/(2*n))*(4-((-1 + n)-1/2)/(2*n-1))-((7/2) + (3*(1-1/(2*n))))) = (32 + (8*(n-4)))/(-1 + (2*n)) := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (32 + (8*(n-4)))/(-1 + (2*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 18. -/
private theorem scalar_row_17 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-1 + n + (-1*n*(1/h))) ∧ (-1 + n + (-1*n*(1/h)))-1/2 ≤ 5*(2*n-1) ∧
      h*(5-((-1 + n + (-1*n*(1/h)))-1/2)/(2*n-1))-(4 + h + (3*a)) ≤ radialCost n 3 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-1 + n + (-1*n*(1/(3-1/(2*n)))))-1/2 = (51 + (8*((n-4)^2)) + (44*(n-4)))/(-2 + (12*n)) := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (51 + (8*((n-4)^2)) + (44*(n-4)))/(-2 + (12*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 5*(2*n-1)-((-1 + n + (-1*n*(1/(3-1/(2*n)))))-1/2) = (1559 + (112*((n-4)^2)) + (836*(n-4)))/(-2 + (12*n)) := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (1559 + (112*((n-4)^2)) + (836*(n-4)))/(-2 + (12*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 3-((3-1/(2*n))*(5-((-1 + n + (-1*n*(1/(3-1/(2*n)))))-1/2)/(2*n-1))-(4 + (3-1/(2*n)) + (3*(1-1/(2*n))))) = (63 + (16*(n-4)))/(-2 + (4*n)) := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (63 + (16*(n-4)))/(-2 + (4*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 19. -/
private theorem scalar_row_18 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-2 + (2*n)) ∧ (-2 + (2*n))-1/2 ≤ 5*(2*n-1) ∧
      h*(5-((-2 + (2*n))-1/2)/(2*n-1))-(4 + (3*a)) ≤ radialCost n 3 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-2 + (2*n))-1/2 = (11 + (4*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (11 + (4*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 5*(2*n-1)-((-2 + (2*n))-1/2) = (59 + (16*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (59 + (16*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 3-((3-1/(2*n))*(5-((-2 + (2*n))-1/2)/(2*n-1))-(4 + (3*(1-1/(2*n))))) = (24 + (6*(n-4)))/(-1 + (2*n)) := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (24 + (6*(n-4)))/(-1 + (2*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 20. -/
private theorem scalar_row_19 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-2 + (2*n) + (-2*n*(1/h))) ∧ (-2 + (2*n) + (-2*n*(1/h)))-1/2 ≤ 5*(2*n-1) ∧
      h*(5-((-2 + (2*n) + (-2*n*(1/h)))-1/2)/(2*n-1))-(1 + a + (2*h)) ≤ radialCost n 3 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-2 + (2*n) + (-2*n*(1/(3-1/(2*n)))))-1/2 = (125 + (16*((n-4)^2)) + (94*(n-4)))/(-2 + (12*n)) := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (125 + (16*((n-4)^2)) + (94*(n-4)))/(-2 + (12*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 5*(2*n-1)-((-2 + (2*n) + (-2*n*(1/(3-1/(2*n)))))-1/2) = (1485 + (104*((n-4)^2)) + (786*(n-4)))/(-2 + (12*n)) := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (1485 + (104*((n-4)^2)) + (786*(n-4)))/(-2 + (12*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 3-((3-1/(2*n))*(5-((-2 + (2*n) + (-2*n*(1/(3-1/(2*n)))))-1/2)/(2*n-1))-(1 + (1-1/(2*n)) + (2*(3-1/(2*n))))) = (23 + (6*(n-4)))/(-1 + (2*n)) := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (23 + (6*(n-4)))/(-1 + (2*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 21. -/
private theorem scalar_row_20 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-3 + (3*n) + (-1*n*(1/h))) ∧ (-3 + (3*n) + (-1*n*(1/h)))-1/2 ≤ 5*(2*n-1) ∧
      h*(5-((-3 + (3*n) + (-1*n*(1/h)))-1/2)/(2*n-1))-(1 + a + h) ≤ radialCost n 3 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-3 + (3*n) + (-1*n*(1/(3-1/(2*n)))))-1/2 = (327 + (32*((n-4)^2)) + (208*(n-4)))/(-2 + (12*n)) := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (327 + (32*((n-4)^2)) + (208*(n-4)))/(-2 + (12*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 5*(2*n-1)-((-3 + (3*n) + (-1*n*(1/(3-1/(2*n)))))-1/2) = (1283 + (88*((n-4)^2)) + (672*(n-4)))/(-2 + (12*n)) := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (1283 + (88*((n-4)^2)) + (672*(n-4)))/(-2 + (12*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 3-((3-1/(2*n))*(5-((-3 + (3*n) + (-1*n*(1/(3-1/(2*n)))))-1/2)/(2*n-1))-(1 + (1-1/(2*n)) + (3-1/(2*n)))) = (31 + (8*(n-4)))/(-2 + (4*n)) := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (31 + (8*(n-4)))/(-2 + (4*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 22. -/
private theorem scalar_row_21 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-4 + (4*n)) ∧ (-4 + (4*n))-1/2 ≤ 5*(2*n-1) ∧
      h*(5-((-4 + (4*n))-1/2)/(2*n-1))-(1 + a) ≤ radialCost n 3 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-4 + (4*n))-1/2 = (23 + (8*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (23 + (8*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 5*(2*n-1)-((-4 + (4*n))-1/2) = (47 + (12*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (47 + (12*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 3-((3-1/(2*n))*(5-((-4 + (4*n))-1/2)/(2*n-1))-(1 + (1-1/(2*n)))) = (8 + (2*(n-4)))/(-1 + (2*n)) := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (8 + (2*(n-4)))/(-1 + (2*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 23. -/
private theorem scalar_row_22 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-1 + n) ∧ (-1 + n)-1/2 ≤ 5*(2*n-1) ∧
      h*(5-((-1 + n)-1/2)/(2*n-1))-((11/2) + (4*a)) ≤ radialCost n 3 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-1 + n)-1/2 = (5 + (2*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (5 + (2*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 5*(2*n-1)-((-1 + n)-1/2) = (65 + (18*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (65 + (18*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 3-((3-1/(2*n))*(5-((-1 + n)-1/2)/(2*n-1))-((11/2) + (4*(1-1/(2*n))))) = (32 + (8*(n-4)))/(-1 + (2*n)) := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (32 + (8*(n-4)))/(-1 + (2*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 24. -/
private theorem scalar_row_23 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-2 + (2*n) + (-1*n*(1/h))) ∧ (-2 + (2*n) + (-1*n*(1/h)))-1/2 ≤ 5*(2*n-1) ∧
      h*(5-((-2 + (2*n) + (-1*n*(1/h)))-1/2)/(2*n-1))-((5/2) + h + (2*a)) ≤ radialCost n 3 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-2 + (2*n) + (-1*n*(1/(3-1/(2*n)))))-1/2 = (189 + (20*((n-4)^2)) + (126*(n-4)))/(-2 + (12*n)) := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (189 + (20*((n-4)^2)) + (126*(n-4)))/(-2 + (12*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 5*(2*n-1)-((-2 + (2*n) + (-1*n*(1/(3-1/(2*n)))))-1/2) = (1421 + (100*((n-4)^2)) + (754*(n-4)))/(-2 + (12*n)) := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (1421 + (100*((n-4)^2)) + (754*(n-4)))/(-2 + (12*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 3-((3-1/(2*n))*(5-((-2 + (2*n) + (-1*n*(1/(3-1/(2*n)))))-1/2)/(2*n-1))-((5/2) + (3-1/(2*n)) + (2*(1-1/(2*n))))) = (47 + (12*(n-4)))/(-2 + (4*n)) := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (47 + (12*(n-4)))/(-2 + (4*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 25. -/
private theorem scalar_row_24 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-3 + (3*n)) ∧ (-3 + (3*n))-1/2 ≤ 5*(2*n-1) ∧
      h*(5-((-3 + (3*n))-1/2)/(2*n-1))-((5/2) + (2*a)) ≤ radialCost n 3 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-3 + (3*n))-1/2 = (17 + (6*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (17 + (6*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 5*(2*n-1)-((-3 + (3*n))-1/2) = (53 + (14*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (53 + (14*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 3-((3-1/(2*n))*(5-((-3 + (3*n))-1/2)/(2*n-1))-((5/2) + (2*(1-1/(2*n))))) = (16 + (4*(n-4)))/(-1 + (2*n)) := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (16 + (4*(n-4)))/(-1 + (2*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 26. -/
private theorem scalar_row_25 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-3 + (3*n) + (-2*n*(1/h))) ∧ (-3 + (3*n) + (-2*n*(1/h)))-1/2 ≤ 5*(2*n-1) ∧
      h*(5-((-3 + (3*n) + (-2*n*(1/h)))-1/2)/(2*n-1))-((-1/2) + (2*h)) ≤ radialCost n 3 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-3 + (3*n) + (-2*n*(1/(3-1/(2*n)))))-1/2 = (263 + (28*((n-4)^2)) + (176*(n-4)))/(-2 + (12*n)) := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (263 + (28*((n-4)^2)) + (176*(n-4)))/(-2 + (12*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 5*(2*n-1)-((-3 + (3*n) + (-2*n*(1/(3-1/(2*n)))))-1/2) = (1347 + (92*((n-4)^2)) + (704*(n-4)))/(-2 + (12*n)) := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (1347 + (92*((n-4)^2)) + (704*(n-4)))/(-2 + (12*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 3-((3-1/(2*n))*(5-((-3 + (3*n) + (-2*n*(1/(3-1/(2*n)))))-1/2)/(2*n-1))-((-1/2) + (2*(3-1/(2*n))))) = (15 + (4*(n-4)))/(-1 + (2*n)) := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (15 + (4*(n-4)))/(-1 + (2*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 27. -/
private theorem scalar_row_26 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-4 + (4*n) + (-1*n*(1/h))) ∧ (-4 + (4*n) + (-1*n*(1/h)))-1/2 ≤ 5*(2*n-1) ∧
      h*(5-((-4 + (4*n) + (-1*n*(1/h)))-1/2)/(2*n-1))-((-1/2) + h) ≤ radialCost n 3 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-4 + (4*n) + (-1*n*(1/(3-1/(2*n)))))-1/2 = (465 + (44*((n-4)^2)) + (290*(n-4)))/(-2 + (12*n)) := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (465 + (44*((n-4)^2)) + (290*(n-4)))/(-2 + (12*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 5*(2*n-1)-((-4 + (4*n) + (-1*n*(1/(3-1/(2*n)))))-1/2) = (1145 + (76*((n-4)^2)) + (590*(n-4)))/(-2 + (12*n)) := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (1145 + (76*((n-4)^2)) + (590*(n-4)))/(-2 + (12*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 3-((3-1/(2*n))*(5-((-4 + (4*n) + (-1*n*(1/(3-1/(2*n)))))-1/2)/(2*n-1))-((-1/2) + (3-1/(2*n)))) = (15 + (4*(n-4)))/(-2 + (4*n)) := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (15 + (4*(n-4)))/(-2 + (4*n)) := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): scalar quotient exponent row 28. -/
private theorem scalar_row_27 {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    (1/2 : ℝ) ≤ (-5 + (5*n)) ∧ (-5 + (5*n))-1/2 ≤ 5*(2*n-1) ∧
      h*(5-((-5 + (5*n))-1/2)/(2*n-1))-(-1/2) ≤ radialCost n 3 := by
  dsimp
  have hn0 : 0 < n := by linarith
  have hd : 0 < 2*n-1 := by linarith
  have h6 : 0 < 6*n-1 := by linarith
  have hz : 0 ≤ n-4 := by linarith
  have hHid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have he : (-5 + (5*n))-1/2 = (29 + (10*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (29 + (10*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : 5*(2*n-1)-((-5 + (5*n))-1/2) = (41 + (10*(n-4)))/2 := by
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ (41 + (10*(n-4)))/2 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith
  · have he : radialCost n 3-((3-1/(2*n))*(5-((-5 + (5*n))-1/2)/(2*n-1))-(-1/2)) = 0/1 := by
      unfold radialCost
      try rw [hHid]
      field_simp (disch := nlinarith)
      ring
    have hp : (0 : ℝ) ≤ 0/1 := by
      apply div_nonneg
      · positivity
      · linarith
    linarith

/-- Graph node RIIE2-M (review C4): exhaustive positive-coordinate scalar
quotient exponent table. Repeated identical monomials are represented once.
Each row records (radial order, outgoing power, incoming power, denominator power).
The half-power condition, cap, and exact cost bound are proved over all real n≥4. -/
theorem scalar_quotient_exponents {n : ℝ} (hn : 4 ≤ n) :
    let a := 1-1/(2*n)
    let h := 3-1/(2*n)
    ∀ x ∈ ([
      (1, (-1 + n), (-1/2), 1),
      (2, (-2 + n), (-1/2), 2),
      (2, (-1 + n + (-1*n*(1/h))), (1 + a + h), 3),
      (2, (-2 + (2*n)), (1 + a), 3),
      (2, (-1 + n), ((5/2) + (2*a)), 3),
      (2, (-2 + (2*n) + (-1*n*(1/h))), ((-1/2) + h), 3),
      (2, (-3 + (3*n)), (-1/2), 3),
      (3, (-3 + n), (-1/2), 3),
      (3, (-2 + n + (-1*n*(1/h))), (1 + a), 3),
      (3, (-1 + n + (-1*n*(1/h))), (2 + h + (2*a)), 4),
      (3, (-2 + (2*n)), (2 + (2*a)), 4),
      (3, (-2 + n), ((5/2) + (2*a)), 4),
      (3, (-3 + (2*n) + (-1*n*(1/h))), ((-1/2) + h), 4),
      (3, (-4 + (3*n)), (-1/2), 4),
      (3, (-2 + n + (-1*n*(1/h))), (1 + a + h), 4),
      (3, (-3 + (2*n)), (1 + a), 4),
      (3, (-1 + n), ((7/2) + (3*a)), 4),
      (3, (-1 + n + (-1*n*(1/h))), (4 + h + (3*a)), 5),
      (3, (-2 + (2*n)), (4 + (3*a)), 5),
      (3, (-2 + (2*n) + (-2*n*(1/h))), (1 + a + (2*h)), 5),
      (3, (-3 + (3*n) + (-1*n*(1/h))), (1 + a + h), 5),
      (3, (-4 + (4*n)), (1 + a), 5),
      (3, (-1 + n), ((11/2) + (4*a)), 5),
      (3, (-2 + (2*n) + (-1*n*(1/h))), ((5/2) + h + (2*a)), 5),
      (3, (-3 + (3*n)), ((5/2) + (2*a)), 5),
      (3, (-3 + (3*n) + (-2*n*(1/h))), ((-1/2) + (2*h)), 5),
      (3, (-4 + (4*n) + (-1*n*(1/h))), ((-1/2) + h), 5),
      (3, (-5 + (5*n)), (-1/2), 5)
      ] : List (ℝ × ℝ × ℝ × ℝ)),
      (1/2 : ℝ) ≤ x.2.1 ∧ x.2.1-1/2 ≤ x.2.2.2*(2*n-1) ∧
      h*(x.2.2.2-(x.2.1-1/2)/(2*n-1))-x.2.2.1 ≤ radialCost n x.1 := by
  dsimp
  rintro ⟨j, p, q, k⟩ hx
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
  rcases hx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact scalar_row_0 hn
  · exact scalar_row_1 hn
  · exact scalar_row_2 hn
  · exact scalar_row_3 hn
  · exact scalar_row_4 hn
  · exact scalar_row_5 hn
  · exact scalar_row_6 hn
  · exact scalar_row_7 hn
  · exact scalar_row_8 hn
  · exact scalar_row_9 hn
  · exact scalar_row_10 hn
  · exact scalar_row_11 hn
  · exact scalar_row_12 hn
  · exact scalar_row_13 hn
  · exact scalar_row_14 hn
  · exact scalar_row_15 hn
  · exact scalar_row_16 hn
  · exact scalar_row_17 hn
  · exact scalar_row_18 hn
  · exact scalar_row_19 hn
  · exact scalar_row_20 hn
  · exact scalar_row_21 hn
  · exact scalar_row_22 hn
  · exact scalar_row_23 hn
  · exact scalar_row_24 hn
  · exact scalar_row_25 hn
  · exact scalar_row_26 hn
  · exact scalar_row_27 hn

end CriticalCollapse.RiiEps
