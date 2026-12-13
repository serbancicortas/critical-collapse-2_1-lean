module

public import CriticalCollapse.Proofs.RiiOwnerC.MonomialComparison

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open RiiOwnerC

/-- One monomial in the cancelled lapse transport source (arXiv v1 L.1872). -/
private theorem combinedKernel_term_0 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K*m^((6*N-1)/(4*N^2))) :
    let q := (2*N-1)/(2*N)
    let beta := (6*N-1)/(4*N^2)
    (X^((q + (2 + (2 * q))):ℝ)*Y^((0 + 0):ℝ)*m^((0 + 0):ℝ)) ≤ (1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3)) := by
  intro q beta
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have h0 : 0 ≤ (0 + 0)-0 := by
    have he : (0 + 0)-0 = 0/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h1 : 0 ≤ beta*((0 + 0)-0)+(0 + 0)-0 := by
    have he : beta*((0 + 0)-0)+(0 + 0)-0 = 0/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h2 : 0 ≤ (q + (2 + (2 * q)))+beta*((0 + 0)-0)+(0 + 0)-0-(2 + (3 * q)) := by
    have he : (q + (2 + (2 * q)))+beta*((0 + 0)-0)+(0 + 0)-0-(2 + (3 * q)) = 0/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h3 : 0 ≤ 4*N-((0 + 0)-0) := by
    have he : 4*N-((0 + 0)-0) = (16 + (4 * (N-4)))/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have H := monomial_le_common (a:=(q + (2 + (2 * q)))) (b:=(0 + 0)) (d:=(0 + 0))
    (A:=(2 + (3 * q))) (B:=0) (D:=0) (L:=4*N)
    hX hX1 hY hm hmX hK hcurve (by linarith only [h0]) h1
    (by linarith only [h2]) (by linarith only [h3])
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero,mul_one,one_mul]
  have t0 : 0 ≤ X^(3*q+2) := by positivity
  have t1 : 0 ≤ Y^(N-2)*m^(-1/2:ℝ) := by positivity
  have t2 : 0 ≤ X^(-3/2:ℝ)*Y^(N-2) := by positivity
  have t3 : 0 ≤ X^(beta-3/2)*Y^(N-3) := by positivity
  ring_nf at t0 t1 t2 t3 ⊢
  linarith only [t0,t1,t2,t3]

/-- One monomial in the cancelled lapse transport source (arXiv v1 L.1872). -/
private theorem combinedKernel_term_1 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K*m^((6*N-1)/(4*N^2))) :
    let q := (2*N-1)/(2*N)
    let beta := (6*N-1)/(4*N^2)
    (X^((q + 0):ℝ)*Y^((0 + (-2 + N)):ℝ)*m^((0 + (-1/2:ℝ)):ℝ)) ≤ (1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3)) := by
  intro q beta
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have h0 : 0 ≤ (0 + (-2 + N))-(-2 + N) := by
    have he : (0 + (-2 + N))-(-2 + N) = 0/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h1 : 0 ≤ beta*((0 + (-2 + N))-(-2 + N))+(0 + (-1/2:ℝ))-(-1/2:ℝ) := by
    have he : beta*((0 + (-2 + N))-(-2 + N))+(0 + (-1/2:ℝ))-(-1/2:ℝ) = 0/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h2 : 0 ≤ (q + 0)+beta*((0 + (-2 + N))-(-2 + N))+(0 + (-1/2:ℝ))-(-1/2:ℝ)-0 := by
    have he : (q + 0)+beta*((0 + (-2 + N))-(-2 + N))+(0 + (-1/2:ℝ))-(-1/2:ℝ)-0 = (7 + (2 * (N-4)))/(2 * N) := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h3 : 0 ≤ 4*N-((0 + (-2 + N))-(-2 + N)) := by
    have he : 4*N-((0 + (-2 + N))-(-2 + N)) = (16 + (4 * (N-4)))/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have H := monomial_le_common (a:=(q + 0)) (b:=(0 + (-2 + N))) (d:=(0 + (-1/2:ℝ)))
    (A:=0) (B:=(-2 + N)) (D:=(-1/2:ℝ)) (L:=4*N)
    hX hX1 hY hm hmX hK hcurve (by linarith only [h0]) h1
    (by linarith only [h2]) (by linarith only [h3])
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero,mul_one,one_mul]
  have t0 : 0 ≤ X^(3*q+2) := by positivity
  have t1 : 0 ≤ Y^(N-2)*m^(-1/2:ℝ) := by positivity
  have t2 : 0 ≤ X^(-3/2:ℝ)*Y^(N-2) := by positivity
  have t3 : 0 ≤ X^(beta-3/2)*Y^(N-3) := by positivity
  ring_nf at t0 t1 t2 t3 ⊢
  linarith only [t0,t1,t2,t3]

/-- One monomial in the cancelled lapse transport source (arXiv v1 L.1872). -/
private theorem combinedKernel_term_2 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K*m^((6*N-1)/(4*N^2))) :
    let q := (2*N-1)/(2*N)
    let beta := (6*N-1)/(4*N^2)
    (X^((q + (1 + q) + (1 + q)):ℝ)*Y^((0 + 0 + 0):ℝ)*m^((0 + 0 + 0):ℝ)) ≤ (1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3)) := by
  intro q beta
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have h0 : 0 ≤ (0 + 0 + 0)-0 := by
    have he : (0 + 0 + 0)-0 = 0/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h1 : 0 ≤ beta*((0 + 0 + 0)-0)+(0 + 0 + 0)-0 := by
    have he : beta*((0 + 0 + 0)-0)+(0 + 0 + 0)-0 = 0/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h2 : 0 ≤ (q + (1 + q) + (1 + q))+beta*((0 + 0 + 0)-0)+(0 + 0 + 0)-0-(2 + (3 * q)) := by
    have he : (q + (1 + q) + (1 + q))+beta*((0 + 0 + 0)-0)+(0 + 0 + 0)-0-(2 + (3 * q)) = 0/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h3 : 0 ≤ 4*N-((0 + 0 + 0)-0) := by
    have he : 4*N-((0 + 0 + 0)-0) = (16 + (4 * (N-4)))/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have H := monomial_le_common (a:=(q + (1 + q) + (1 + q))) (b:=(0 + 0 + 0)) (d:=(0 + 0 + 0))
    (A:=(2 + (3 * q))) (B:=0) (D:=0) (L:=4*N)
    hX hX1 hY hm hmX hK hcurve (by linarith only [h0]) h1
    (by linarith only [h2]) (by linarith only [h3])
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero,mul_one,one_mul]
  have t0 : 0 ≤ X^(3*q+2) := by positivity
  have t1 : 0 ≤ Y^(N-2)*m^(-1/2:ℝ) := by positivity
  have t2 : 0 ≤ X^(-3/2:ℝ)*Y^(N-2) := by positivity
  have t3 : 0 ≤ X^(beta-3/2)*Y^(N-3) := by positivity
  ring_nf at t0 t1 t2 t3 ⊢
  linarith only [t0,t1,t2,t3]

/-- One monomial in the cancelled lapse transport source (arXiv v1 L.1872). -/
private theorem combinedKernel_term_3 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K*m^((6*N-1)/(4*N^2))) :
    let q := (2*N-1)/(2*N)
    let beta := (6*N-1)/(4*N^2)
    (X^((q + (1 + q) + 0):ℝ)*Y^((0 + 0 + (-1 + N)):ℝ)*m^((0 + 0 + (-1/2:ℝ)):ℝ)) ≤ (1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3)) := by
  intro q beta
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have h0 : 0 ≤ (0 + 0 + (-1 + N))-(-2 + N) := by
    have he : (0 + 0 + (-1 + N))-(-2 + N) = 1/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h1 : 0 ≤ beta*((0 + 0 + (-1 + N))-(-2 + N))+(0 + 0 + (-1/2:ℝ))-(-1/2:ℝ) := by
    have he : beta*((0 + 0 + (-1 + N))-(-2 + N))+(0 + 0 + (-1/2:ℝ))-(-1/2:ℝ) = (23 + (6 * (N-4)))/(4 * (N^2)) := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h2 : 0 ≤ (q + (1 + q) + 0)+beta*((0 + 0 + (-1 + N))-(-2 + N))+(0 + 0 + (-1/2:ℝ))-(-1/2:ℝ)-0 := by
    have he : (q + (1 + q) + 0)+beta*((0 + 0 + (-1 + N))-(-2 + N))+(0 + 0 + (-1/2:ℝ))-(-1/2:ℝ)-0 = (199 + (12 * ((N-4)^2)) + (98 * (N-4)))/(4 * (N^2)) := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h3 : 0 ≤ 4*N-((0 + 0 + (-1 + N))-(-2 + N)) := by
    have he : 4*N-((0 + 0 + (-1 + N))-(-2 + N)) = (15 + (4 * (N-4)))/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have H := monomial_le_common (a:=(q + (1 + q) + 0)) (b:=(0 + 0 + (-1 + N))) (d:=(0 + 0 + (-1/2:ℝ)))
    (A:=0) (B:=(-2 + N)) (D:=(-1/2:ℝ)) (L:=4*N)
    hX hX1 hY hm hmX hK hcurve (by linarith only [h0]) h1
    (by linarith only [h2]) (by linarith only [h3])
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero,mul_one,one_mul]
  have t0 : 0 ≤ X^(3*q+2) := by positivity
  have t1 : 0 ≤ Y^(N-2)*m^(-1/2:ℝ) := by positivity
  have t2 : 0 ≤ X^(-3/2:ℝ)*Y^(N-2) := by positivity
  have t3 : 0 ≤ X^(beta-3/2)*Y^(N-3) := by positivity
  ring_nf at t0 t1 t2 t3 ⊢
  linarith only [t0,t1,t2,t3]

/-- One monomial in the cancelled lapse transport source (arXiv v1 L.1872). -/
private theorem combinedKernel_term_4 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K*m^((6*N-1)/(4*N^2))) :
    let q := (2*N-1)/(2*N)
    let beta := (6*N-1)/(4*N^2)
    (X^((q + 0 + (1 + q)):ℝ)*Y^((0 + (-1 + N) + 0):ℝ)*m^((0 + (-1/2:ℝ) + 0):ℝ)) ≤ (1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3)) := by
  intro q beta
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have h0 : 0 ≤ (0 + (-1 + N) + 0)-(-2 + N) := by
    have he : (0 + (-1 + N) + 0)-(-2 + N) = 1/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h1 : 0 ≤ beta*((0 + (-1 + N) + 0)-(-2 + N))+(0 + (-1/2:ℝ) + 0)-(-1/2:ℝ) := by
    have he : beta*((0 + (-1 + N) + 0)-(-2 + N))+(0 + (-1/2:ℝ) + 0)-(-1/2:ℝ) = (23 + (6 * (N-4)))/(4 * (N^2)) := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h2 : 0 ≤ (q + 0 + (1 + q))+beta*((0 + (-1 + N) + 0)-(-2 + N))+(0 + (-1/2:ℝ) + 0)-(-1/2:ℝ)-0 := by
    have he : (q + 0 + (1 + q))+beta*((0 + (-1 + N) + 0)-(-2 + N))+(0 + (-1/2:ℝ) + 0)-(-1/2:ℝ)-0 = (199 + (12 * ((N-4)^2)) + (98 * (N-4)))/(4 * (N^2)) := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h3 : 0 ≤ 4*N-((0 + (-1 + N) + 0)-(-2 + N)) := by
    have he : 4*N-((0 + (-1 + N) + 0)-(-2 + N)) = (15 + (4 * (N-4)))/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have H := monomial_le_common (a:=(q + 0 + (1 + q))) (b:=(0 + (-1 + N) + 0)) (d:=(0 + (-1/2:ℝ) + 0))
    (A:=0) (B:=(-2 + N)) (D:=(-1/2:ℝ)) (L:=4*N)
    hX hX1 hY hm hmX hK hcurve (by linarith only [h0]) h1
    (by linarith only [h2]) (by linarith only [h3])
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero,mul_one,one_mul]
  have t0 : 0 ≤ X^(3*q+2) := by positivity
  have t1 : 0 ≤ Y^(N-2)*m^(-1/2:ℝ) := by positivity
  have t2 : 0 ≤ X^(-3/2:ℝ)*Y^(N-2) := by positivity
  have t3 : 0 ≤ X^(beta-3/2)*Y^(N-3) := by positivity
  ring_nf at t0 t1 t2 t3 ⊢
  linarith only [t0,t1,t2,t3]

/-- One monomial in the cancelled lapse transport source (arXiv v1 L.1872). -/
private theorem combinedKernel_term_5 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K*m^((6*N-1)/(4*N^2))) :
    let q := (2*N-1)/(2*N)
    let beta := (6*N-1)/(4*N^2)
    (X^((q + 0 + 0):ℝ)*Y^((0 + (-1 + N) + (-1 + N)):ℝ)*m^((0 + (-1/2:ℝ) + (-1/2:ℝ)):ℝ)) ≤ (1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3)) := by
  intro q beta
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have h0 : 0 ≤ (0 + (-1 + N) + (-1 + N))-(-2 + N) := by
    have he : (0 + (-1 + N) + (-1 + N))-(-2 + N) = (4 + (N-4))/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h1 : 0 ≤ beta*((0 + (-1 + N) + (-1 + N))-(-2 + N))+(0 + (-1/2:ℝ) + (-1/2:ℝ))-(-1/2:ℝ) := by
    have he : beta*((0 + (-1 + N) + (-1 + N))-(-2 + N))+(0 + (-1/2:ℝ) + (-1/2:ℝ))-(-1/2:ℝ) = (15 + (4 * (N-4)))/(4 * N) := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h2 : 0 ≤ (q + 0 + 0)+beta*((0 + (-1 + N) + (-1 + N))-(-2 + N))+(0 + (-1/2:ℝ) + (-1/2:ℝ))-(-1/2:ℝ)-0 := by
    have he : (q + 0 + 0)+beta*((0 + (-1 + N) + (-1 + N))-(-2 + N))+(0 + (-1/2:ℝ) + (-1/2:ℝ))-(-1/2:ℝ)-0 = (29 + (8 * (N-4)))/(4 * N) := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h3 : 0 ≤ 4*N-((0 + (-1 + N) + (-1 + N))-(-2 + N)) := by
    have he : 4*N-((0 + (-1 + N) + (-1 + N))-(-2 + N)) = (12 + (3 * (N-4)))/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have H := monomial_le_common (a:=(q + 0 + 0)) (b:=(0 + (-1 + N) + (-1 + N))) (d:=(0 + (-1/2:ℝ) + (-1/2:ℝ)))
    (A:=0) (B:=(-2 + N)) (D:=(-1/2:ℝ)) (L:=4*N)
    hX hX1 hY hm hmX hK hcurve (by linarith only [h0]) h1
    (by linarith only [h2]) (by linarith only [h3])
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero,mul_one,one_mul]
  have t0 : 0 ≤ X^(3*q+2) := by positivity
  have t1 : 0 ≤ Y^(N-2)*m^(-1/2:ℝ) := by positivity
  have t2 : 0 ≤ X^(-3/2:ℝ)*Y^(N-2) := by positivity
  have t3 : 0 ≤ X^(beta-3/2)*Y^(N-3) := by positivity
  ring_nf at t0 t1 t2 t3 ⊢
  linarith only [t0,t1,t2,t3]

/-- One monomial in the cancelled lapse transport source (arXiv v1 L.1872). -/
private theorem combinedKernel_term_6 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K*m^((6*N-1)/(4*N^2))) :
    let q := (2*N-1)/(2*N)
    let beta := (6*N-1)/(4*N^2)
    (X^(((-1 + beta) + (3 + (3 * q))):ℝ)*Y^((0 + 0):ℝ)*m^((0 + 0):ℝ)) ≤ (1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3)) := by
  intro q beta
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have h0 : 0 ≤ (0 + 0)-0 := by
    have he : (0 + 0)-0 = 0/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h1 : 0 ≤ beta*((0 + 0)-0)+(0 + 0)-0 := by
    have he : beta*((0 + 0)-0)+(0 + 0)-0 = 0/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h2 : 0 ≤ ((-1 + beta) + (3 + (3 * q)))+beta*((0 + 0)-0)+(0 + 0)-0-(2 + (3 * q)) := by
    have he : ((-1 + beta) + (3 + (3 * q)))+beta*((0 + 0)-0)+(0 + 0)-0-(2 + (3 * q)) = (23 + (6 * (N-4)))/(4 * (N^2)) := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h3 : 0 ≤ 4*N-((0 + 0)-0) := by
    have he : 4*N-((0 + 0)-0) = (16 + (4 * (N-4)))/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have H := monomial_le_common (a:=((-1 + beta) + (3 + (3 * q)))) (b:=(0 + 0)) (d:=(0 + 0))
    (A:=(2 + (3 * q))) (B:=0) (D:=0) (L:=4*N)
    hX hX1 hY hm hmX hK hcurve (by linarith only [h0]) h1
    (by linarith only [h2]) (by linarith only [h3])
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero,mul_one,one_mul]
  have t0 : 0 ≤ X^(3*q+2) := by positivity
  have t1 : 0 ≤ Y^(N-2)*m^(-1/2:ℝ) := by positivity
  have t2 : 0 ≤ X^(-3/2:ℝ)*Y^(N-2) := by positivity
  have t3 : 0 ≤ X^(beta-3/2)*Y^(N-3) := by positivity
  ring_nf at t0 t1 t2 t3 ⊢
  linarith only [t0,t1,t2,t3]

/-- One monomial in the cancelled lapse transport source (arXiv v1 L.1872). -/
private theorem combinedKernel_term_7 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K*m^((6*N-1)/(4*N^2))) :
    let q := (2*N-1)/(2*N)
    let beta := (6*N-1)/(4*N^2)
    (X^(((-1 + beta) + (-1/2:ℝ)):ℝ)*Y^((0 + (-3 + N)):ℝ)*m^((0 + 0):ℝ)) ≤ (1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3)) := by
  intro q beta
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have h0 : 0 ≤ (0 + (-3 + N))-(-3 + N) := by
    have he : (0 + (-3 + N))-(-3 + N) = 0/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h1 : 0 ≤ beta*((0 + (-3 + N))-(-3 + N))+(0 + 0)-0 := by
    have he : beta*((0 + (-3 + N))-(-3 + N))+(0 + 0)-0 = 0/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h2 : 0 ≤ ((-1 + beta) + (-1/2:ℝ))+beta*((0 + (-3 + N))-(-3 + N))+(0 + 0)-0-((-3/2:ℝ) + beta) := by
    have he : ((-1 + beta) + (-1/2:ℝ))+beta*((0 + (-3 + N))-(-3 + N))+(0 + 0)-0-((-3/2:ℝ) + beta) = 0/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h3 : 0 ≤ 4*N-((0 + (-3 + N))-(-3 + N)) := by
    have he : 4*N-((0 + (-3 + N))-(-3 + N)) = (16 + (4 * (N-4)))/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have H := monomial_le_common (a:=((-1 + beta) + (-1/2:ℝ))) (b:=(0 + (-3 + N))) (d:=(0 + 0))
    (A:=((-3/2:ℝ) + beta)) (B:=(-3 + N)) (D:=0) (L:=4*N)
    hX hX1 hY hm hmX hK hcurve (by linarith only [h0]) h1
    (by linarith only [h2]) (by linarith only [h3])
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero,mul_one,one_mul]
  have t0 : 0 ≤ X^(3*q+2) := by positivity
  have t1 : 0 ≤ Y^(N-2)*m^(-1/2:ℝ) := by positivity
  have t2 : 0 ≤ X^(-3/2:ℝ)*Y^(N-2) := by positivity
  have t3 : 0 ≤ X^(beta-3/2)*Y^(N-3) := by positivity
  ring_nf at t0 t1 t2 t3 ⊢
  linarith only [t0,t1,t2,t3]

/-- One monomial in the cancelled lapse transport source (arXiv v1 L.1872). -/
private theorem combinedKernel_term_8 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K*m^((6*N-1)/(4*N^2))) :
    let q := (2*N-1)/(2*N)
    let beta := (6*N-1)/(4*N^2)
    (X^(((-1 + beta) + (1 + q)):ℝ)*Y^((0 + (-2 + N)):ℝ)*m^((0 + (-1/2:ℝ)):ℝ)) ≤ (1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3)) := by
  intro q beta
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have h0 : 0 ≤ (0 + (-2 + N))-(-2 + N) := by
    have he : (0 + (-2 + N))-(-2 + N) = 0/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h1 : 0 ≤ beta*((0 + (-2 + N))-(-2 + N))+(0 + (-1/2:ℝ))-(-1/2:ℝ) := by
    have he : beta*((0 + (-2 + N))-(-2 + N))+(0 + (-1/2:ℝ))-(-1/2:ℝ) = 0/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h2 : 0 ≤ ((-1 + beta) + (1 + q))+beta*((0 + (-2 + N))-(-2 + N))+(0 + (-1/2:ℝ))-(-1/2:ℝ)-0 := by
    have he : ((-1 + beta) + (1 + q))+beta*((0 + (-2 + N))-(-2 + N))+(0 + (-1/2:ℝ))-(-1/2:ℝ)-0 = (79 + (4 * ((N-4)^2)) + (36 * (N-4)))/(4 * (N^2)) := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h3 : 0 ≤ 4*N-((0 + (-2 + N))-(-2 + N)) := by
    have he : 4*N-((0 + (-2 + N))-(-2 + N)) = (16 + (4 * (N-4)))/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have H := monomial_le_common (a:=((-1 + beta) + (1 + q))) (b:=(0 + (-2 + N))) (d:=(0 + (-1/2:ℝ)))
    (A:=0) (B:=(-2 + N)) (D:=(-1/2:ℝ)) (L:=4*N)
    hX hX1 hY hm hmX hK hcurve (by linarith only [h0]) h1
    (by linarith only [h2]) (by linarith only [h3])
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero,mul_one,one_mul]
  have t0 : 0 ≤ X^(3*q+2) := by positivity
  have t1 : 0 ≤ Y^(N-2)*m^(-1/2:ℝ) := by positivity
  have t2 : 0 ≤ X^(-3/2:ℝ)*Y^(N-2) := by positivity
  have t3 : 0 ≤ X^(beta-3/2)*Y^(N-3) := by positivity
  ring_nf at t0 t1 t2 t3 ⊢
  linarith only [t0,t1,t2,t3]

/-- One monomial in the cancelled lapse transport source (arXiv v1 L.1872). -/
private theorem combinedKernel_term_9 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K*m^((6*N-1)/(4*N^2))) :
    let q := (2*N-1)/(2*N)
    let beta := (6*N-1)/(4*N^2)
    (X^(((1 + (2 * q)) + (1 + q)):ℝ)*Y^((0 + 0):ℝ)*m^((0 + 0):ℝ)) ≤ (1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3)) := by
  intro q beta
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have h0 : 0 ≤ (0 + 0)-0 := by
    have he : (0 + 0)-0 = 0/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h1 : 0 ≤ beta*((0 + 0)-0)+(0 + 0)-0 := by
    have he : beta*((0 + 0)-0)+(0 + 0)-0 = 0/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h2 : 0 ≤ ((1 + (2 * q)) + (1 + q))+beta*((0 + 0)-0)+(0 + 0)-0-(2 + (3 * q)) := by
    have he : ((1 + (2 * q)) + (1 + q))+beta*((0 + 0)-0)+(0 + 0)-0-(2 + (3 * q)) = 0/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h3 : 0 ≤ 4*N-((0 + 0)-0) := by
    have he : 4*N-((0 + 0)-0) = (16 + (4 * (N-4)))/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have H := monomial_le_common (a:=((1 + (2 * q)) + (1 + q))) (b:=(0 + 0)) (d:=(0 + 0))
    (A:=(2 + (3 * q))) (B:=0) (D:=0) (L:=4*N)
    hX hX1 hY hm hmX hK hcurve (by linarith only [h0]) h1
    (by linarith only [h2]) (by linarith only [h3])
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero,mul_one,one_mul]
  have t0 : 0 ≤ X^(3*q+2) := by positivity
  have t1 : 0 ≤ Y^(N-2)*m^(-1/2:ℝ) := by positivity
  have t2 : 0 ≤ X^(-3/2:ℝ)*Y^(N-2) := by positivity
  have t3 : 0 ≤ X^(beta-3/2)*Y^(N-3) := by positivity
  ring_nf at t0 t1 t2 t3 ⊢
  linarith only [t0,t1,t2,t3]

/-- One monomial in the cancelled lapse transport source (arXiv v1 L.1872). -/
private theorem combinedKernel_term_10 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K*m^((6*N-1)/(4*N^2))) :
    let q := (2*N-1)/(2*N)
    let beta := (6*N-1)/(4*N^2)
    (X^(((1 + (2 * q)) + (-1/2:ℝ)):ℝ)*Y^((0 + (-1 + N)):ℝ)*m^((0 + 0):ℝ)) ≤ (1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3)) := by
  intro q beta
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have h0 : 0 ≤ (0 + (-1 + N))-(-2 + N) := by
    have he : (0 + (-1 + N))-(-2 + N) = 1/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h1 : 0 ≤ beta*((0 + (-1 + N))-(-2 + N))+(0 + 0)-(-1/2:ℝ) := by
    have he : beta*((0 + (-1 + N))-(-2 + N))+(0 + 0)-(-1/2:ℝ) = (55 + (2 * ((N-4)^2)) + (22 * (N-4)))/(4 * (N^2)) := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h2 : 0 ≤ ((1 + (2 * q)) + (-1/2:ℝ))+beta*((0 + (-1 + N))-(-2 + N))+(0 + 0)-(-1/2:ℝ)-0 := by
    have he : ((1 + (2 * q)) + (-1/2:ℝ))+beta*((0 + (-1 + N))-(-2 + N))+(0 + 0)-(-1/2:ℝ)-0 = (199 + (12 * ((N-4)^2)) + (98 * (N-4)))/(4 * (N^2)) := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h3 : 0 ≤ 4*N-((0 + (-1 + N))-(-2 + N)) := by
    have he : 4*N-((0 + (-1 + N))-(-2 + N)) = (15 + (4 * (N-4)))/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have H := monomial_le_common (a:=((1 + (2 * q)) + (-1/2:ℝ))) (b:=(0 + (-1 + N))) (d:=(0 + 0))
    (A:=0) (B:=(-2 + N)) (D:=(-1/2:ℝ)) (L:=4*N)
    hX hX1 hY hm hmX hK hcurve (by linarith only [h0]) h1
    (by linarith only [h2]) (by linarith only [h3])
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero,mul_one,one_mul]
  have t0 : 0 ≤ X^(3*q+2) := by positivity
  have t1 : 0 ≤ Y^(N-2)*m^(-1/2:ℝ) := by positivity
  have t2 : 0 ≤ X^(-3/2:ℝ)*Y^(N-2) := by positivity
  have t3 : 0 ≤ X^(beta-3/2)*Y^(N-3) := by positivity
  ring_nf at t0 t1 t2 t3 ⊢
  linarith only [t0,t1,t2,t3]

/-- One monomial in the cancelled lapse transport source (arXiv v1 L.1872). -/
private theorem combinedKernel_term_11 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K*m^((6*N-1)/(4*N^2))) :
    let q := (2*N-1)/(2*N)
    let beta := (6*N-1)/(4*N^2)
    (X^(((-3/2:ℝ) + (1 + q)):ℝ)*Y^(((-2 + N) + 0):ℝ)*m^((0 + 0):ℝ)) ≤ (1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3)) := by
  intro q beta
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have h0 : 0 ≤ ((-2 + N) + 0)-(-2 + N) := by
    have he : ((-2 + N) + 0)-(-2 + N) = 0/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h1 : 0 ≤ beta*(((-2 + N) + 0)-(-2 + N))+(0 + 0)-(-1/2:ℝ) := by
    have he : beta*(((-2 + N) + 0)-(-2 + N))+(0 + 0)-(-1/2:ℝ) = 1/2 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h2 : 0 ≤ ((-3/2:ℝ) + (1 + q))+beta*(((-2 + N) + 0)-(-2 + N))+(0 + 0)-(-1/2:ℝ)-0 := by
    have he : ((-3/2:ℝ) + (1 + q))+beta*(((-2 + N) + 0)-(-2 + N))+(0 + 0)-(-1/2:ℝ)-0 = (7 + (2 * (N-4)))/(2 * N) := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h3 : 0 ≤ 4*N-(((-2 + N) + 0)-(-2 + N)) := by
    have he : 4*N-(((-2 + N) + 0)-(-2 + N)) = (16 + (4 * (N-4)))/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have H := monomial_le_common (a:=((-3/2:ℝ) + (1 + q))) (b:=((-2 + N) + 0)) (d:=(0 + 0))
    (A:=0) (B:=(-2 + N)) (D:=(-1/2:ℝ)) (L:=4*N)
    hX hX1 hY hm hmX hK hcurve (by linarith only [h0]) h1
    (by linarith only [h2]) (by linarith only [h3])
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero,mul_one,one_mul]
  have t0 : 0 ≤ X^(3*q+2) := by positivity
  have t1 : 0 ≤ Y^(N-2)*m^(-1/2:ℝ) := by positivity
  have t2 : 0 ≤ X^(-3/2:ℝ)*Y^(N-2) := by positivity
  have t3 : 0 ≤ X^(beta-3/2)*Y^(N-3) := by positivity
  ring_nf at t0 t1 t2 t3 ⊢
  linarith only [t0,t1,t2,t3]

/-- One monomial in the cancelled lapse transport source (arXiv v1 L.1872). -/
private theorem combinedKernel_term_12 (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K*m^((6*N-1)/(4*N^2))) :
    let q := (2*N-1)/(2*N)
    let beta := (6*N-1)/(4*N^2)
    (X^(((-3/2:ℝ) + (-1/2:ℝ)):ℝ)*Y^(((-2 + N) + (-1 + N)):ℝ)*m^((0 + 0):ℝ)) ≤ (1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3)) := by
  intro q beta
  have hz : 0 ≤ N-4 := by linarith
  have hN0 : N ≠ 0 := by linarith
  have h0 : 0 ≤ ((-2 + N) + (-1 + N))-(-2 + N) := by
    have he : ((-2 + N) + (-1 + N))-(-2 + N) = (3 + (N-4))/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h1 : 0 ≤ beta*(((-2 + N) + (-1 + N))-(-2 + N))+(0 + 0)-0 := by
    have he : beta*(((-2 + N) + (-1 + N))-(-2 + N))+(0 + 0)-0 = (69 + (6 * ((N-4)^2)) + (41 * (N-4)))/(4 * (N^2)) := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h2 : 0 ≤ ((-3/2:ℝ) + (-1/2:ℝ))+beta*(((-2 + N) + (-1 + N))-(-2 + N))+(0 + 0)-0-(-3/2:ℝ) := by
    have he : ((-3/2:ℝ) + (-1/2:ℝ))+beta*(((-2 + N) + (-1 + N))-(-2 + N))+(0 + 0)-0-(-3/2:ℝ) = (37 + (4 * ((N-4)^2)) + (25 * (N-4)))/(4 * (N^2)) := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have h3 : 0 ≤ 4*N-(((-2 + N) + (-1 + N))-(-2 + N)) := by
    have he : 4*N-(((-2 + N) + (-1 + N))-(-2 + N)) = (13 + (3 * (N-4)))/1 := by
      try dsimp only [q,beta]
      all_goals field_simp
      all_goals ring
    rw [he] <;> positivity
  have H := monomial_le_common (a:=((-3/2:ℝ) + (-1/2:ℝ))) (b:=((-2 + N) + (-1 + N))) (d:=(0 + 0))
    (A:=(-3/2:ℝ)) (B:=(-2 + N)) (D:=0) (L:=4*N)
    hX hX1 hY hm hmX hK hcurve (by linarith only [h0]) h1
    (by linarith only [h2]) (by linarith only [h3])
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Real.rpow_zero,mul_one,one_mul]
  have t0 : 0 ≤ X^(3*q+2) := by positivity
  have t1 : 0 ≤ Y^(N-2)*m^(-1/2:ℝ) := by positivity
  have t2 : 0 ≤ X^(-3/2:ℝ)*Y^(N-2) := by positivity
  have t3 : 0 ≤ X^(beta-3/2)*Y^(N-3) := by positivity
  ring_nf at t0 t1 t2 t3 ⊢
  linarith only [t0,t1,t2,t3]

/-- Source weight comparisons for the combined third lapse transport (arXiv v1 L.1872). -/
theorem combinedKernel_termsA (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K*m^((6*N-1)/(4*N^2))) :
    let q := (2*N-1)/(2*N)
    let beta := (6*N-1)/(4*N^2)
    (X^((q + (2 + (2 * q))):ℝ)*Y^((0 + 0):ℝ)*m^((0 + 0):ℝ)) ≤ (1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3)) ∧
    (X^((q + 0):ℝ)*Y^((0 + (-2 + N)):ℝ)*m^((0 + (-1/2:ℝ)):ℝ)) ≤ (1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3)) ∧
    (X^((q + (1 + q) + (1 + q)):ℝ)*Y^((0 + 0 + 0):ℝ)*m^((0 + 0 + 0):ℝ)) ≤ (1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3)) ∧
    (X^((q + (1 + q) + 0):ℝ)*Y^((0 + 0 + (-1 + N)):ℝ)*m^((0 + 0 + (-1/2:ℝ)):ℝ)) ≤ (1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3)) ∧
    (X^((q + 0 + (1 + q)):ℝ)*Y^((0 + (-1 + N) + 0):ℝ)*m^((0 + (-1/2:ℝ) + 0):ℝ)) ≤ (1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3)) ∧
    (X^((q + 0 + 0):ℝ)*Y^((0 + (-1 + N) + (-1 + N)):ℝ)*m^((0 + (-1/2:ℝ) + (-1/2:ℝ)):ℝ)) ≤ (1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3)) ∧
    (X^(((-1 + beta) + (3 + (3 * q))):ℝ)*Y^((0 + 0):ℝ)*m^((0 + 0):ℝ)) ≤ (1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3)) ∧
    (X^(((-1 + beta) + (-1/2:ℝ)):ℝ)*Y^((0 + (-3 + N)):ℝ)*m^((0 + 0):ℝ)) ≤ (1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3)) ∧
    (X^(((-1 + beta) + (1 + q)):ℝ)*Y^((0 + (-2 + N)):ℝ)*m^((0 + (-1/2:ℝ)):ℝ)) ≤ (1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3)) ∧
    (X^(((1 + (2 * q)) + (1 + q)):ℝ)*Y^((0 + 0):ℝ)*m^((0 + 0):ℝ)) ≤ (1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3)) ∧
    (X^(((1 + (2 * q)) + (-1/2:ℝ)):ℝ)*Y^((0 + (-1 + N)):ℝ)*m^((0 + 0):ℝ)) ≤ (1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3)) ∧
    (X^(((-3/2:ℝ) + (1 + q)):ℝ)*Y^(((-2 + N) + 0):ℝ)*m^((0 + 0):ℝ)) ≤ (1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3)) ∧
    (X^(((-3/2:ℝ) + (-1/2:ℝ)):ℝ)*Y^(((-2 + N) + (-1 + N)):ℝ)*m^((0 + 0):ℝ)) ≤ (1+K)^(4*N)*(X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3)) := by
  exact ⟨combinedKernel_term_0 N hN hX hX1 hY hm hmX hK hcurve,combinedKernel_term_1 N hN hX hX1 hY hm hmX hK hcurve,combinedKernel_term_2 N hN hX hX1 hY hm hmX hK hcurve,combinedKernel_term_3 N hN hX hX1 hY hm hmX hK hcurve,combinedKernel_term_4 N hN hX hX1 hY hm hmX hK hcurve,combinedKernel_term_5 N hN hX hX1 hY hm hmX hK hcurve,combinedKernel_term_6 N hN hX hX1 hY hm hmX hK hcurve,combinedKernel_term_7 N hN hX hX1 hY hm hmX hK hcurve,combinedKernel_term_8 N hN hX hX1 hY hm hmX hK hcurve,combinedKernel_term_9 N hN hX hX1 hY hm hmX hK hcurve,combinedKernel_term_10 N hN hX hX1 hY hm hmX hK hcurve,combinedKernel_term_11 N hN hX hX1 hY hm hmX hK hcurve,combinedKernel_term_12 N hN hX hX1 hY hm hmX hK hcurve⟩

end CriticalCollapse.B0ChainARecovery.Prio3
