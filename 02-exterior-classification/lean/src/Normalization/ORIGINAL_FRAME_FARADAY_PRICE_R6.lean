import TOD2_NORM_ORIGINAL_CUT_GEOMETRY_GERM
import TOD2_NORM_HAMILTONIAN_SAME_CUT_ASSEMBLED_R5
import TOD2_NORM_CURVATURE_FRAME_FINITE_TRANSFER_R4

/-! Close the physical Faraday and Ricci prices using only the
tangential coordinate curvature of the same cut. In particular
nothing about the two-normal curvature was needed for the
Hamiltonian part of the argument. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators ContDiff Topology Manifold
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4100
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

theorem norm_original_cut_physical_Faraday_from_tangent_coordinate_curvature
    (G FF : Cov2) (q N : E→F) (h K : SpatialCov2) (x : E)
    (M : MetricConnectionAt G (q x))
    (D : OriginalCutGeomGerm G q N h K x)
    (em : EinsteinMaxwellAt G FF (q x))
    (u : Ix3→E) (uB : ∀i,‖u i‖≤2)
    (uO : ∀a b,chartB G (q x) (Fin.cases (N x) (fun i=>(fderiv ℝ q x) (u i)) a)
      (Fin.cases (N x) (fun i=>(fderiv ℝ q x) (u i)) b)=normDFrame a b)
    (s k : ℝ) (k0 : 0≤k)
    (kb : ∀i j,|K x i j|≤k)
    (coordRm : ∀a b c d : Ix3,
      |normLowerCurvature G (q x) ((fderiv ℝ q x) (endUnitAxis a)) ((fderiv ℝ q x) (endUnitAxis b))
        ((fderiv ℝ q x) (endUnitAxis c)) ((fderiv ℝ q x) (endUnitAxis d))|≤s)
    (constraint : let J := fderiv ℝ q x
      let e : Ix4→F := Fin.cases (N x) (fun i=>J (u i))
      let AF := normFramePullMat (normFrameRows e) (FF (q x))
      let Kin (i j : Ix3) := endMatrixPair (K x) (u i) (u j)
      let Rp (i j : Ix3) := chartB G (q x)
        (J (normCutIntrinsicR (normCutIntrinsicGamma h) x (u i) (u j) (u j))) (J (u i))
      (∑a,∑b,(AF a b)^2)=(∑i,∑j,Rp i j)+(∑i,Kin i i)^2-(∑i,∑j,(Kin i j)^2)) :
    let e : Ix4→F := Fin.cases (N x) (fun i=>(fderiv ℝ q x) (u i))
    let AF := normFramePullMat (normFrameRows e) (FF (q x))
    (∀i j,|AF i j|≤Real.sqrt (9*(1296*s+3*(36*k)^2))) ∧
    (∀i j,|normActualHamiltonianRicci G (q x) e i j|≤144*(1296*s+3*(36*k)^2)) := by
  intro e AF
  let J := fderiv ℝ q x
  let a := fun i:Ix3=>J (endUnitAxis i)
  let L := normCutIntrinsicGamma h
  let Kin (i j : Ix3) := endMatrixPair (K x) (u i) (u j)
  let Rp (i j : Ix3) := chartB G (q x) (J (normCutIntrinsicR L x (u i) (u j) (u j))) (J (u i))
  have row (i b : Ix3) : |u i b|≤2 := (by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (u i) b : |u i b|≤‖u i‖).trans (uB i)
  have expansion (i : Ix3) : J (u i)=∑b,u i b • a b := by
    have z := congrArg J (sum_smul_endUnitAxis (u i))
    simpa only [map_sum,map_smul,a] using z.symm
  have C (i j : Ix3) :
      |normActualHamiltonianCurvature G (q x) e i.succ j.succ i.succ j.succ|≤1296*s := by
    change |normLowerCurvature G (q x) (J (u i)) (J (u j)) (J (u j)) (J (u i))|≤_
    rw [expansion i,expansion j]
    exact (norm_actual_Rm_four_finite_tangent_prices G (q x) a 2 s (by norm_num) coordRm
      (u i) (u j) (u j) (u i) (row i) (row j) (row j) (row i)).trans_eq (by norm_num)
  have kB (i j : Ix3) : |Kin i j|≤36*k := by
    refine (endMatrixPair_bound kb (u i) (u j)).trans ?_
    have X := mul_le_mul_of_nonneg_left (uB i) (by positivity : 0≤9*k)
    have Y := mul_le_mul X (uB j) (norm_nonneg _) (by positivity : 0≤9*k*2)
    exact Y.trans_eq (by ring)
  have P (i j : Ix3) : |Rp i j|≤1296*s+2*(36*k)^2 := by
    have B := norm_actual_cut_Gauss_Hamiltonian_slots G q N L (fun y=>endMatrixPair (K y))
      x M D.regj D.regN D.regL D.regK D.split D.orthogonal D.normal u i j i j
    change normActualHamiltonianCurvature G (q x) e i.succ j.succ i.succ j.succ=
      Rp i j+Kin j j*Kin i i-Kin i j*Kin j i at B
    have Q : Rp i j=normActualHamiltonianCurvature G (q x) e i.succ j.succ i.succ j.succ-
      Kin j j*Kin i i+Kin i j*Kin j i := by linarith only [B]
    rw [Q]
    have cap (a b c d : Ix3) : |Kin a b*Kin c d|≤(36*k)^2 := by
      rw [abs_mul,pow_two]
      exact mul_le_mul (kB a b) (kB c d) (abs_nonneg _) (by positivity)
    refine ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
    exact (add_le_add (add_le_add (C i j) (cap j j i i)) (cap i j j i)).trans_eq (by ring)
  have T := norm_original_Faraday_Ricci_from_same_cut_constraint e em uO Kin Rp
    (1296*s+2*(36*k)^2) (36*k) (by positivity) P kB constraint
  have eq : 1296*s+2*(36*k)^2+(36*k)^2=1296*s+3*(36*k)^2 := by ring
  simpa only [eq] using T

end
end EMClassification
#print axioms EMClassification.norm_original_cut_physical_Faraday_from_tangent_coordinate_curvature
