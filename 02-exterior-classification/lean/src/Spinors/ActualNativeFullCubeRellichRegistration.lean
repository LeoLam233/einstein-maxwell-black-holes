import integration_tod3.SpinActualOpenAndFullPhysicalCubes
import integration_tod3.SpinActualNativeCompactMetricExtension
import integration_tod3.SpinActualNativeMetricCompatibility

/-! A chart-local smooth scalar (one of the four real spinor
slots) supplies the actual full cube Rellich packet. The global
smooth extension is only a proof device and is exactly the same
jet near the full cell, including all boundary points in its closure. -/
namespace EMClassification.Tod3.SpinCompactness
open Set Filter Function MeasureTheory Tod4 SpinWeak SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12500000

theorem actual_native_chart_sequence_registers_full_cube_Rellich
    (a c e L : ℝ) (Lp : 0<L) (Ω : Set SpaceModel) (Ωo : IsOpen Ω)
    (cover : actualSpaceCubeCL.symm '' actualClosedCube a c e L⊆Ω)
    (f : ℕ→SpaceModel→ℝ) (smooth : ∀ n,ContDiffOn ℝ ∞ (f n) Ω)
    (ML : ∀ n,MemLp (f n ∘ actualSpaceCubeCL.symm) 2 (cubeLebesgue.restrict (cubeCell a c e L)))
    (M G : ℝ) (Gp : 0≤G)
    (bound : ∀ n,‖(ML n).toLp (f n ∘ actualSpaceCubeCL.symm)‖≤M)
    (gradient : ∀ n,
      (∫ y in cubeCell a c e L,(normCutSpatialPartial (f n) (actualSpaceCubeCL.symm y) 0)^2 ∂cubeLebesgue)+
      (∫ y in cubeCell a c e L,(normCutSpatialPartial (f n) (actualSpaceCubeCL.symm y) 1)^2 ∂cubeLebesgue)+
      (∫ y in cubeCell a c e L,(normCutSpatialPartial (f n) (actualSpaceCubeCL.symm y) 2)^2 ∂cubeLebesgue)≤G) :
    ∃ P : ActualWrittenCubeSequence a c e L,
      ∀ n,P.u n=(ML n).toLp (f n ∘ actualSpaceCubeCL.symm) := by
  let K := actualSpaceCubeCL.symm '' actualClosedCube a c e L
  have KC : IsCompact K := (actual_closed_cartesian_cube_compact a c e L).image actualSpaceCubeCL.symm.continuous
  obtain ⟨χ,χs,_χc,χsub,_χbounds,χone⟩ := actual_native_compact_spatial_plateau KC Ωo cover
  let z := fun n x=>χ x*f n x
  let v := fun n y=>z n (actualSpaceCubeCL.symm y)
  let F := fun n (x y w : ℝ)=>v n ((x,y),w)
  let A := fun i n (x y w : ℝ)=>chartDirectional (cubeCoordinate i) (v n) ((x,y),w)
  have Z (n : ℕ) : ContDiff ℝ ∞ (z n) :=
    actual_native_cutoff_local_smooth_product Ωo χ (f n) χs χsub (smooth n)
  have V (n : ℕ) : ContDiff ℝ ∞ (v n) := (Z n).comp actualSpaceCubeCL.symm.contDiff
  have C (n : ℕ) (i : Fin 3) : Continuous (chartDirectional (cubeCoordinate i) (v n)) :=
    (((V n).fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).continuous
  have germs (n : ℕ) {x : SpaceModel} (hx : x∈K) : z n=ᶠ[𝓝 x] f n :=
    (χone.filter_mono (nhds_le_nhdsSet hx)).mono (fun w hw=>by simp [z,show χ w=1 from hw])
  have sub := actual_full_cell_sub_closed_cartesian_cube a c e L
  have q (n : ℕ) {y : CubePoint} (hy : y∈cubeCell a c e L) :
      v n y=f n (actualSpaceCubeCL.symm y) :=
    (germs n ⟨y,sub hy,rfl⟩).eq_of_nhds
  have d (n : ℕ) (i : Fin 3) {y : CubePoint} (hy : y∈cubeCell a c e L) :
      chartDirectional (cubeCoordinate i) (v n) y=
        normCutSpatialPartial (f n) (actualSpaceCubeCL.symm y) i := by
    have T := actual_native_spin_scalar_partial_transport (z n) (actualSpaceCubeCL.symm y) i
      ((Z n).differentiable (by simp) _)
    change chartDirectional (cubeCoordinate i) (v n) (actualSpaceCubeCL (actualSpaceCubeCL.symm y))=_ at T
    rw [actualSpaceCubeCL.apply_symm_apply] at T
    rw [T,normCutSpatialPartial,normCutSpatialPartial,(germs n ⟨y,sub hy,rfl⟩).fderiv_eq]
  let μ := cubeLebesgue.restrict (cubeCell a c e L)
  have μm : MeasurableSet (cubeCell a c e L) := (measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc
  let P : ActualWrittenCubeSequence a c e L := {
    Lpositive := Lp
    M := M
    G := G
    Gnonnegative := Gp
    f := F
    fx := A 0
    fy := A 1
    fz := A 2
    cf := fun n=>(V n).continuous
    cx := fun n=>C n 0
    cy := fun n=>C n 1
    cz := fun n=>C n 2
    dx := by
      intro n x y w
      have H := actual_cube_axis_affine_line_derivative (v n) ((x,y),w) 0 x
        ((V n).differentiable (by simp) _)
      have eq (t : ℝ) : (((x,y),w):CubePoint)+(t-x) • cubeCoordinate 0=((t,y),w) := by
        change ((x+(t-x)*1,y+(t-x)*0),w+(t-x)*0)=_
        simp [sub_eq_add_neg]
      simpa only [eq,F,A] using H
    dy := by
      intro n x y w
      have H := actual_cube_axis_affine_line_derivative (v n) ((x,y),w) 1 y
        ((V n).differentiable (by simp) _)
      have eq (t : ℝ) : (((x,y),w):CubePoint)+(t-y) • cubeCoordinate 1=((x,t),w) := by
        change ((x+(t-y)*0,y+(t-y)*1),w+(t-y)*0)=_
        simp [sub_eq_add_neg]
      simpa only [eq,F,A] using H
    dz := by
      intro n x y w
      have H := actual_cube_axis_affine_line_derivative (v n) ((x,y),w) 2 w
        ((V n).differentiable (by simp) _)
      have eq (t : ℝ) : (((x,y),w):CubePoint)+(t-w) • cubeCoordinate 2=((x,y),t) := by
        change ((x+(t-w)*0,y+(t-w)*0),w+(t-w)*1)=_
        simp [sub_eq_add_neg]
      simpa only [eq,F,A] using H
    u := fun n=>(ML n).toLp (f n ∘ actualSpaceCubeCL.symm)
    repr := fun n=>((MemLp.coeFn_toLp (ML n)).trans ((ae_restrict_mem μm).mono fun _ h=>(q n h).symm))
    bound := bound
    gradient := by
      intro n
      have B (i : Fin 3) : (∫ y in cubeCell a c e L,(chartDirectional (cubeCoordinate i) (v n) y)^2 ∂cubeLebesgue)=
          ∫ y in cubeCell a c e L,(normCutSpatialPartial (f n) (actualSpaceCubeCL.symm y) i)^2 ∂cubeLebesgue :=
        integral_congr_ae ((ae_restrict_mem μm).mono fun _ h=>congrArg (fun w : ℝ=>w^2) (d n i h))
      change (∫ y, (chartDirectional (cubeCoordinate 0) (v n) y)^2 ∂μ)+
        (∫ y, (chartDirectional (cubeCoordinate 1) (v n) y)^2 ∂μ)+
        (∫ y, (chartDirectional (cubeCoordinate 2) (v n) y)^2 ∂μ)≤G
      rw [B 0,B 1,B 2]
      exact gradient n }
  exact ⟨P,fun _=>rfl⟩

#print axioms actual_native_chart_sequence_registers_full_cube_Rellich
end
end EMClassification.Tod3.SpinCompactness
