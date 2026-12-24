import integration_tod3.RestActualMaxwellSchurRecovery

/-! Explicit original Faraday field reconstructs from the two
real stationary potential gradients with smooth functions of
the actual timelike metric. No extra near-flat smallness is
needed for the exact identity. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Tod4
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

def restPhysicalRecoveredSpatial (G : Matrix Ix4 Ix4 ℝ) (s : ℝ)
    (e m : Ix3→ℝ) : Matrix Ix3 Ix3 ℝ :=
  let Q := G⁻¹
  let H := restStationarySchur G
  let E := orthoEM2 e 0
  let ρ := Real.sqrt (-G.det)
  let R := restSpatialBlock (orthoEM2 0 (fun j=>s/ρ*m j))
  H*(R-restSpatialBlock (Q*E*Q.transpose))*H.transpose

def restPhysicalRecoveredFaraday (G : Matrix Ix4 Ix4 ℝ) (s : ℝ)
    (e m : Ix3→ℝ) : Matrix Ix4 Ix4 ℝ :=
  let B := restPhysicalRecoveredSpatial G s e m
  orthoEM2 e ![B 1 2,B 2 0,B 0 1]

theorem rest_orthoEM2_spatial_block_ignores_electric
    (e e' m : Ix3→ℝ) :
    restSpatialBlock (orthoEM2 e m)=restSpatialBlock (orthoEM2 e' m) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [restSpatialBlock,orthoEM2,Fin.succ]

theorem rest_ortho_electric_has_zero_spatial_block (e : Ix3→ℝ) :
    restSpatialBlock (orthoEM2 e 0)=0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [restSpatialBlock,orthoEM2,Fin.succ]

theorem rest_ortho_electric_time_true (e : Ix3→ℝ) (i : Ix3) :
    orthoEM2 e 0 0 i.succ=e i ∧ orthoEM2 e 0 i.succ 0= -e i := by
  fin_cases i <;> norm_num [orthoEM2,Fin.succ]

theorem rest_true_magnetic_potential_reads_raised_spatial_from_same_Hodge
    (g F : Cov2) (x : SpaceTimeModel) (s : ℝ) (m : Ix3→ℝ)
    (hs : s=1 ∨ s= -1) (hd : (g x).det<0) (hF : ∀ i j,F x i j= -F x j i)
    (hM : ∀ i : Ix3,m i=s*hodgeTwo g F x 0 i.succ) :
    restSpatialBlock (raiseTwo g F x)=
      restSpatialBlock (orthoEM2 0 (fun j=>s/(Real.sqrt (-(g x).det))*m j)) := by
  let ρ := Real.sqrt (-(g x).det)
  let R := raiseTwo g F x
  have ρ0 : 0<ρ := Real.sqrt_pos.2 (neg_pos.mpr hd)
  have S : ∀ i j,R i j= -R j i := rest_actual_raised_two_skew g F x hF
  have J := orthoEM2_general_skew R S
  rcases rest_actual_Hodge_cyclic_time_slots g F x hF with ⟨H1,H2,H3⟩
  have a (i : Ix3) (j k : Ix4) (E : hodgeTwo g F x 0 i.succ=ρ*R j k) :
      R j k=s/ρ*m i := by
    rw [hM i,E]
    rcases hs with h | h <;> rw [h] <;> field_simp [ρ0.ne']
  have c : (![R 2 3,R 3 1,R 1 2] : Ix3→ℝ)=(fun i=>s/ρ*m i) := by
    funext i
    fin_cases i
    · exact a 0 2 3 H1
    · exact a 1 3 1 H2
    · exact a 2 1 2 H3
  change restSpatialBlock R=restSpatialBlock (orthoEM2 0 (fun j=>s/ρ*m j))
  calc
    _=restSpatialBlock (orthoEM2 ![R 0 1,R 0 2,R 0 3] ![R 2 3,R 3 1,R 1 2]) := congrArg restSpatialBlock J
    _=restSpatialBlock (orthoEM2 0 ![R 2 3,R 3 1,R 1 2]) :=
      rest_orthoEM2_spatial_block_ignores_electric _ _ _
    _=_ := by rw [c]

set_option maxHeartbeats 850000 in
theorem rest_true_Faraday_exact_from_same_two_timelike_gradients
    (g F : Cov2) (x : SpaceTimeModel) (s : ℝ) (e m : Ix3→ℝ)
    (hs : s=1 ∨ s= -1) (hd : (g x).det<0) (hT : g x 0 0<0)
    (hg : (g x).transpose=g x)
    (hF : ∀ i j,F x i j= -F x j i)
    (hE : ∀ i : Ix3,e i=F x 0 i.succ)
    (hM : ∀ i : Ix3,m i=s*hodgeTwo g F x 0 i.succ) :
    F x=restPhysicalRecoveredFaraday (g x) s e m := by
  let G := g x
  let E := orthoEM2 e 0
  let ρ := Real.sqrt (-G.det)
  have hE0 (j : Ix4) : F x 0 j=E 0 j := by
    refine Fin.cases ?_ (fun i=>?_ ) j
    · have q : F x 0 0=0 := by linarith only [hF 0 0]
      rw [q]
      rfl
    · exact (hE i).symm.trans (rest_ortho_electric_time_true e i).1.symm
  have hEt (j : Ix4) : F x j 0=E j 0 := by
    refine Fin.cases (hE0 0) (fun i=>?_ ) j
    · rw [hF i.succ 0,←hE i]
      exact (rest_ortho_electric_time_true e i).2.symm
  have hB : restSpatialBlock (F x)=restPhysicalRecoveredSpatial G s e m := by
    have H := rest_true_spatial_Maxwell_recovery_by_Schur G (F x) E hg hT.ne
      (isUnit_iff_ne_zero.mpr hd.ne) hE0 hEt
    have zero : restSpatialBlock (F x-E)=restSpatialBlock (F x) := by
      ext a b
      have A := congrArg (fun P : Matrix Ix3 Ix3 ℝ=>P a b)
        (rest_ortho_electric_has_zero_spatial_block e)
      change E a.succ b.succ=0 at A
      change F x a.succ b.succ-E a.succ b.succ=F x a.succ b.succ
      rw [A,sub_zero]
    have e' (A B : Matrix Ix4 Ix4 ℝ) : restSpatialBlock (A-B)=restSpatialBlock A-restSpatialBlock B :=
      rfl
    rw [zero,e'] at H
    have q := rest_true_magnetic_potential_reads_raised_spatial_from_same_Hodge g F x s m hs hd hF hM
    rw [raiseTwo_matrix_product] at q
    change restSpatialBlock (G⁻¹*F x*(G⁻¹).transpose)=restSpatialBlock (orthoEM2 0 (fun j=>s/ρ*m j)) at q
    rw [q] at H
    exact H
  have evec : (![F x 0 1,F x 0 2,F x 0 3] : Ix3→ℝ)=e := by
    funext i
    fin_cases i
    · exact (hE 0).symm
    · exact (hE 1).symm
    · exact (hE 2).symm
  have bvec : (![F x 2 3,F x 3 1,F x 1 2] : Ix3→ℝ)=
      ![restPhysicalRecoveredSpatial G s e m 1 2,restPhysicalRecoveredSpatial G s e m 2 0,
        restPhysicalRecoveredSpatial G s e m 0 1] := by
    funext i
    fin_cases i
    · exact congrArg (fun P : Matrix Ix3 Ix3 ℝ=>P 1 2) hB
    · exact congrArg (fun P : Matrix Ix3 Ix3 ℝ=>P 2 0) hB
    · exact congrArg (fun P : Matrix Ix3 Ix3 ℝ=>P 0 1) hB
  unfold restPhysicalRecoveredFaraday
  rw [orthoEM2_general_skew (F x) hF,evec,bvec]

#print axioms rest_true_magnetic_potential_reads_raised_spatial_from_same_Hodge
#print axioms rest_true_Faraday_exact_from_same_two_timelike_gradients
end
end EMClassification.Tod3.RestHarmonic
