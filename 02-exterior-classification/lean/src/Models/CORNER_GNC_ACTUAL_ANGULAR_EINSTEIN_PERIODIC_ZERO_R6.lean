import TOD2_CORNER_GNC_ACTUAL_ANGULAR_RICCI_TRANSPORT_FROM_ORIGINAL_R5
import TOD2_CORNER_GNC_ACTUAL_TIME_FLAT_PHYSICAL_STRESS
import TOD2_CORNER_GNC_PERIODIC_TRANSPORT_AND_STAR_SPLIT_R3

/-! The Einstein–Maxwell right side vanishes at the top screen
transport coefficient. The same genuine periodic time orbit then
eliminates the new angular metric time jet, including κ=0. -/
namespace EMClassification.WedgeEdge
open Set Filter EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem gnc_actual_angular_top_transport_homogeneous_from_EinsteinMaxwell
    (κ:ℝ) (f1 h2 h3 g22 g23 g33:SpaceTimeModel→ℝ)
    (F:Cov2) (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ)
    (X:∀z∈O,gncScreenDet (g22 z) (g23 z) (g33 z)≠0)
    (HF:gncActualTimeFlatOrder O n f1)
    (H2:gncActualTimeFlatOrder O (n+1) h2) (H3:gncActualTimeFlatOrder O (n+1) h3)
    (G22:gncActualTimeFlatOrder O (n+1) g22) (G23:gncActualTimeFlatOrder O (n+1) g23)
    (G33:gncActualTimeFlatOrder O (n+1) g33)
    (i j:Ix4) (hi:gncScreenSlot i) (hj:gncScreenSlot j)
    (W:∀a b:Ix4,gncActualTimeFlatOrder O (n+1) (fun z=>F z a b)) :
    let g := gncActualRadialMetric (fun z=> -2*κ+axisRead 1 z*f1 z) h2 h3 g22 g23 g33
    let P := fun z=>gncActualMetricTimeVariation g z i j
    let V := gncActualRealRadialWord (n+1) P
    (∀ z∈O,(g z).det<0)→
    (∀ z∈O,ricci g z i j=2*emStress g F z i j)→
    ∀x∈O,axisRead 1 x=0→chartPartial V x 0= -(κ*(n+1:ℕ))*V x := by
  let f := fun z=> -2*κ+axisRead 1 z*f1 z
  let g := gncActualRadialMetric f h2 h3 g22 g23 g33
  let P := fun z=>gncActualMetricTimeVariation g z i j
  let V := gncActualRealRadialWord (n+1) P
  dsimp only
  intro Neg EM x hx xr
  have ft : gncActualTimeFlatOrder O (n+1) f :=
    gnc_actual_time_flat_add _ _ O o (n+1) (gnc_actual_time_flat_const O (n+1) (-2*κ))
      (gnc_actual_time_flat_radial_factor O o n f1 HF)
  have G (a b:Ix4) : gncActualTimeFlatOrder O (n+1) (fun z=>g z a b) := by
    have A := gnc_actual_time_flat_weakens _ O (n+1) (n+2) (Nat.le_succ _)
      (gnc_actual_time_flat_radial_factor O o (n+1) f ft)
    have B := gnc_actual_time_flat_weakens _ O (n+1) (n+2) (Nat.le_succ _)
      (gnc_actual_time_flat_radial_factor O o (n+1) h2 H2)
    have D := gnc_actual_time_flat_weakens _ O (n+1) (n+2) (Nat.le_succ _)
      (gnc_actual_time_flat_radial_factor O o (n+1) h3 H3)
    fin_cases a <;> fin_cases b <;>
      first | exact A | exact B | exact D | exact G22 | exact G23 | exact G33 | exact gnc_actual_time_flat_const O _ _
  have I := gnc_actual_time_flat_same_physical_Maxwell_stress g F O o (n+1) G Neg W i j
  have Q : EqOn (fun z=>chartPartial (fun u=>ricci g u i j) z 0)
      (fun z=>2*gncActualTimePartial (fun u=>emStress g F u i j) z) O := by
    intro z hz
    have A : (fun u=>ricci g u i j)=ᶠ[𝓝 z](fun u=>2*emStress g F u i j) :=
      Filter.Eventually.mono (o.mem_nhds hz) (fun u hu=>EM u hu)
    have P : chartPartial (fun u=>ricci g u i j) z 0=chartPartial
        (fun u=>2*emStress g F u i j) z 0 :=
      congrArg (fun L:SpaceTimeModel→L[ℝ]ℝ=>L (eAxis (0:Ix4))) A.fderiv_eq
    change chartPartial (fun u=>ricci g u i j) z 0=
      2*chartPartial (fun u=>emStress g F u i j) z 0
    have D := ((I.1.contDiffAt (o.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.const_mul (2:ℝ)
    change HasFDerivAt (fun u=>2*emStress g F u i j) _ z at D
    rw [P,chartPartial,D.fderiv]
    rfl
  have S := gnc_actual_real_sheet_filtration_preserved_by_open_germ _ _ O o Q (n+1)
    (gnc_actual_real_sheet_scale_filtration 2 _ O o
      (gnc_actual_smooth_partial_on_open _ O o I.1 0) (n+1) I.2)
  have L := S x hx xr n (Nat.lt_succ_self _)
  have P0 := gnc_true_angular_Ricci_transverse_transport_same_metric κ f1 h2 h3 g22 g23 g33 O o n
    X HF H2 H3 G22 G23 G33 i j hi hj x hx xr Neg
  rw [L] at P0
  change chartPartial V x 0= -(κ*(n+1:ℕ))*V x
  change 0= -(chartPartial V x 0+κ*(n+1:ℕ)*V x) at P0
  linarith only [P0]

theorem gnc_actual_periodic_sheet_transport_zero_on_true_time_orbit
    (f:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (S:ContDiffOn ℝ ∞ f O) (n:ℕ) (x:SpaceTimeModel)
    (orbit:∀t:ℝ,x+t • eAxis 0∈O) (xr:axisRead 1 x=0)
    (P κ:ℝ) (P0:0<P)
    (period:gncActualRealRadialWord (n+1) f x=gncActualRealRadialWord (n+1) f (x+P • eAxis 0))
    (E:∀y∈O,axisRead 1 y=0→
      let V:=gncActualRealRadialWord (n+1) (gncActualTimePartial f)
      chartPartial V y 0= -(κ*(n+1:ℕ))*V y) :
    gncActualRealRadialWord (n+1) (gncActualTimePartial f) x=0 := by
  let z := fun t:ℝ=>x+t • eAxis 0
  let u := fun t:ℝ=>gncActualRealRadialWord (n+1) f (z t)
  let w := fun t:ℝ=>gncActualRealRadialWord (n+1) (gncActualTimePartial f) (z t)
  have zv (t:ℝ) : HasDerivAt z (eAxis 0) t := by
    simpa [z] using (((hasDerivAt_id' t).smul_const (eAxis (0:Ix4))).const_add x)
  have od (t:ℝ) : axisRead 1 (z t)=0 := by
    have X : axisRead 1 (eAxis 0)=0 := by simp [axisRead,eAxis]
    simp only [z,map_add,map_smul,X,xr,smul_zero,add_zero]
  have U (t:ℝ) : HasDerivAt u (w t) t := by
    have D := ((gnc_actual_radial_word_smoothOn f O o S (n+1)).contDiffAt
      (o.mem_nhds (orbit t))).differentiableAt (by simp)
    have R := D.hasFDerivAt.comp_hasDerivAt t (zv t)
    change HasDerivAt u (chartPartial (gncActualRealRadialWord (n+1) f) (z t) 0) t at R
    have U := gnc_actual_radial_word_commutes_with_coordinate_derivative f O o S (n+1) 0 (orbit t)
    change chartPartial (gncActualRealRadialWord (n+1) f) (z t) 0=w t at U
    rwa [U] at R
  have W (t:ℝ) : HasDerivAt w (-(κ*(n+1:ℕ))*w t) t := by
    have SF := gnc_actual_smooth_partial_on_open _ O o S 0
    have D := ((gnc_actual_radial_word_smoothOn _ O o SF (n+1)).contDiffAt
      (o.mem_nhds (orbit t))).differentiableAt (by simp)
    have R := D.hasFDerivAt.comp_hasDerivAt t (zv t)
    change HasDerivAt w
      (chartPartial (gncActualRealRadialWord (n+1) (gncActualTimePartial f)) (z t) 0) t at R
    rw [E (z t) (orbit t) (od t)] at R
    exact R
  have T : u 0=u P := by simpa only [u,z,zero_smul,add_zero] using period
  have Z := gnc_periodic_real_derivative_transport_zero u w P (κ*(n+1:ℕ)) P0 T U W 0
  simpa only [w,z,zero_smul,add_zero] using Z

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_angular_top_transport_homogeneous_from_EinsteinMaxwell
#print axioms EMClassification.WedgeEdge.gnc_actual_periodic_sheet_transport_zero_on_true_time_orbit