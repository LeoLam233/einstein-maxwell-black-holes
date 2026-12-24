import C30RSeatSpin.RealizedSubdivision

/-! Metric size of the actual (not symbolic) refined cells in the fixed space
of the original geometric realization. Vertex names change at each subdivision,
but the point of the original cap remains the same. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Finset Set Function
open scoped BigOperators
noncomputable section
variable {J V : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def evalPoint (p:J→V) (x:J→ℝ) : V := ∑i, x i • p i

theorem eval_flatten (p:J→V) (w:Finset J→ℝ) :
    evalPoint p (flatten w) = evalPoint (actualSpinFinitePhysicalMeshBarycenter p) w := by
  classical
  change (∑i, (∑t:Finset J,if i∈t then units w t else 0) • p i)=_
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  unfold evalPoint
  apply Finset.sum_congr rfl
  intro t _
  simp only [ite_smul,zero_smul,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  unfold actualSpinFinitePhysicalMeshBarycenter units
  rw [←Finset.smul_sum,smul_smul,div_eq_mul_inv]

def Down (K:Set (Finset J)) : Prop := ∀s t:Finset J,t∈K→s⊆t→s.Nonempty→s∈K

def RankThree (K:Set (Finset J)) : Prop := ∀s∈K,Finset.card s≤4

def vertexMesh (K:Set (Finset J)) (p:J→V) (D:ℝ) : Prop :=
  ∀s∈K,∀i∈s,∀j∈s, ‖p i-p j‖≤D

theorem flag_down (K:Set (Finset J)) : Down (flagFaces K) := by
  intro A B hB sub hA
  exact ⟨hA,fun s hs=>hB.2.1 s (sub hs),fun s hs t ht=>hB.2.2 s (sub hs) t (sub ht)⟩

theorem flag_rank {K:Set (Finset J)} (rank:RankThree K) : RankThree (flagFaces K) := by
  classical
  intro T hT
  have sub : T.image Finset.card ⊆ Finset.Icc 1 4 := by
    intro n hn
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (hT.2.1 s hs).2, rank s (hT.2.1 s hs).1⟩
  have inj : Set.InjOn Finset.card (↑T : Set (Finset J)) := by
    intro s hs t ht eq
    rcases hT.2.2 s hs t ht with st|ts
    · exact Finset.eq_of_subset_of_card_le st eq.ge
    · exact (Finset.eq_of_subset_of_card_le ts eq.le).symm
  calc
    T.card = (T.image Finset.card).card := (Finset.card_image_of_injOn inj).symm
    _ ≤ (Finset.Icc 1 4).card := Finset.card_le_card sub
    _ = 4 := by decide

theorem flag_mesh {K:Set (Finset J)} {p:J→V} {D:ℝ} (rank:RankThree K) (nonneg:0≤D)
    (mesh:vertexMesh K p D) : vertexMesh (flagFaces K) (actualSpinFinitePhysicalMeshBarycenter p) ((3/4:ℝ)*D) := by
  intro T hT s hs t ht
  have contract (s t:Finset J) (hs:s∈T) (ht:t∈T) (st:s⊆t) :=
    actual_spin_each_real_nested_face_pair_in_a_native_tetrahedron_contracts_the_actual_mesh_size_by_three_quarters
      p s t (hT.2.1 s hs).2 st (rank t (hT.2.1 t ht).1) D nonneg (mesh t (hT.2.1 t ht).1)
  rcases hT.2.2 s hs t ht with st|ts
  · rw [norm_sub_rev]
    exact contract s t hs ht st
  · exact contract t s ht hs ts

theorem point_cost {p:J→V} {x:J→ℝ} {s:Finset J} {D:ℝ} {j:J}
    (hx:x∈actualSpinClosedBarycentricSimplex s)
    (prices:∀i∈s,‖p i-p j‖≤D) : ‖evalPoint p x-p j‖ ≤ D := by
  have E:evalPoint p x-p j = ∑i,x i • (p i-p j) := by
    unfold evalPoint
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib,←Finset.sum_smul,hx.2.1,one_smul]
  rw [E]
  calc
    _ ≤ ∑i,‖x i • (p i-p j)‖ := norm_sum_le _ _
    _ ≤ ∑i,x i*D := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi:i∈s
      · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hx.1 i)]
        exact mul_le_mul_of_nonneg_left (prices i hi) (hx.1 i)
      · simp [hx.2.2 i hi]
    _ = D := by rw [←Finset.sum_mul,hx.2.1,one_mul]

theorem coordinate_eval (x:J→ℝ) :
    evalPoint (fun i:J=>Pi.single i (1:ℝ)) x = x := by
  classical
  funext k
  unfold evalPoint
  rw [Finset.sum_apply,Finset.sum_eq_single k]
  · simp
  · intro i _ h
    simp [Pi.single_eq_of_ne h.symm]
  · simp

#print axioms flag_mesh
#print axioms eval_flatten
#print axioms point_cost
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin