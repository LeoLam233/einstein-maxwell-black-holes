import TOD2_CORNER_GNC_ACTUAL_RADIAL_RICCI_NEXT_TIME_WORD_R4
import TOD2_CORNER_GNC_ACTUAL_TIME_FLAT_PHYSICAL_STRESS
import TOD2_CORNER_GNC_ACTUAL_RADIAL_DILATION_WORD_R3

/-! After advancing the actual angular Taylor order, the actual
radial Einstein equations eliminate the same new f,h coefficients. -/
namespace EMClassification.WedgeEdge
open Set Filter EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem gnc_actual_sheet_radial_position_raises_word_one
    (u:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (U:ContDiffOn ℝ ∞ u O) (n:ℕ) (x:SpaceTimeModel) (hx:x∈O)
    (xr:axisRead 1 x=0) :
    gncActualRealRadialWord (n+1) (fun z=>axisRead 1 z*u z) x=
      (n+1:ℕ)*gncActualRealRadialWord n u x := by
  have F : ContDiffOn ℝ ∞ (fun z=>axisRead 1 z*u z) O := ((axisRead 1).contDiff.contDiffOn).mul U
  rw [←gnc_actual_radial_profile_reads_actual_sheet_word _ O o F x hx,
    ←gnc_actual_radial_profile_reads_actual_sheet_word u O o U x hx n]
  let v := fun r=>u (gncRadialAffine x r)
  change _=(n+1:ℕ)*iteratedDeriv n v 0
  have V : ContDiffAt ℝ (n+1:ℕ) v 0 :=
    (gnc_actual_radial_profile_smoothAt u O o U x hx).of_le (by simp)
  have E : (fun r=>axisRead 1 (gncRadialAffine x r)*u (gncRadialAffine x r))=id*v := by
    funext r
    change axisRead 1 (gncRadialAffine x r)*v r=r*v r
    rw [congrFun (gnc_actual_radial_position_profile x xr) r]
  have I : ContDiffAt ℝ (n+1:ℕ) (id:ℝ→ℝ) 0 := contDiffAt_id
  rw [E,iteratedDeriv_mul I V,Finset.sum_eq_single 1]
  · rw [Nat.add_sub_cancel,show iteratedDeriv 1 (id:ℝ→ℝ) 0=1 by simp]
    simp
  · intro i hi h1
    have J : iteratedDeriv i (id:ℝ→ℝ) 0=0 := by
      cases i with
      | zero => rfl
      | succ k =>
        have kp : 0<k := by omega
        rw [iteratedDeriv_succ']
        have A : (deriv (id:ℝ→ℝ))=(fun _=>1) := by funext y;simp
        rw [A,iteratedDeriv_const,ite_eq_right kp.ne']
    rw [J,mul_zero,zero_mul]
  · intro H
    exact (H (Finset.mem_range.mpr (by omega))).elim

theorem gnc_actual_radial_Einstein_kills_next_true_metric_word
    (g F:Cov2) (O:Set SpaceTimeModel) (o:IsOpen O)
    (n:ℕ) (x:SpaceTimeModel) (hx:x∈O) (xr:axisRead 1 x=0)
    (i:Ix4) (hi:i≠1)
    (A:∀a b:Ix4,gncActualTimeFlatOrder O (n+2) (fun z=>g z a b))
    (B:∀a b:Ix4,gncActualTimeFlatOrder O (n+1) (fun z=>F z a b))
    (N:∀z∈O,(g z).det<0)
    (Q:∀ b:Ix4,((g x)⁻¹) 1 b=(if b=0 then 1 else 0))
    (EM:∀z∈O,ricci g z 1 i=2*emStress g F z 1 i) :
    gncActualRealRadialWord (n+2) (fun z=>gncActualMetricTimeVariation g z 0 i) x=0 := by
  have B0 (a b:Ix4) : gncActualTimeFlatOrder O (n+1) (fun z=>g z a b) :=
    gnc_actual_time_flat_weakens _ O (n+1) (n+2) (Nat.le_succ _) (A a b)
  have I := gnc_actual_time_flat_same_physical_Maxwell_stress g F O o (n+1) B0 N B 1 i
  have E : EqOn (fun z=>chartPartial (fun y=>ricci g y 1 i) z 0)
      (fun z=>2*gncActualTimePartial (fun y=>emStress g F y 1 i) z) O := by
    intro z hz
    have H : (fun y=>ricci g y 1 i)=ᶠ[𝓝 z](fun y=>2*emStress g F y 1 i) :=
      Filter.Eventually.mono (o.mem_nhds hz) (fun y hy=>EM y hy)
    have P : chartPartial (fun y=>ricci g y 1 i) z 0=
        chartPartial (fun y=>2*emStress g F y 1 i) z 0 :=
      congrArg (fun L:SpaceTimeModel→L[ℝ]ℝ=>L (eAxis (0:Ix4))) H.fderiv_eq
    change chartPartial (fun y=>ricci g y 1 i) z 0=2*chartPartial (fun y=>emStress g F y 1 i) z 0
    have D := ((I.1.contDiffAt (o.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.const_mul (2:ℝ)
    change HasFDerivAt (fun y=>2*emStress g F y 1 i) _ z at D
    rw [P,chartPartial,D.fderiv]
    rfl
  have S := gnc_actual_real_sheet_filtration_preserved_by_open_germ _ _ O o E (n+1)
    (gnc_actual_real_sheet_scale_filtration 2 _ O o
      (gnc_actual_smooth_partial_on_open _ O o I.1 0) (n+1) I.2)
  have L := gnc_actual_radial_Ricci_reads_next_time_word g O o n x hx xr i hi (fun a b=>(A a b).1)
    N (fun a b=>(A a b).2) Q
  rw [S x hx xr n (Nat.lt_succ_self _)] at L
  linarith only [L]

theorem gnc_actual_Gaussian_null_sheet_row_radial_inverse
    (f h2 h3 g22 g23 g33:SpaceTimeModel→ℝ) (x:SpaceTimeModel)
    (xr:axisRead 1 x=0) (D:gncScreenDet (g22 x) (g23 x) (g33 x)≠0) :
    ∀b:Ix4,((gncActualRadialMetric f h2 h3 g22 g23 g33 x)⁻¹) 1 b=if b=0 then 1 else 0 := by
  unfold gncActualRadialMetric gncWrittenMetric
  dsimp only
  simp only [xr,zero_mul]
  rw [gnc_true_matrix_inverse _ _ _ _ _ _ D]
  intro b
  fin_cases b <;> simp [gncInvMat]

theorem gnc_actual_radial_Einstein_kills_same_shift
    (f h2 h3 g22 g23 g33:SpaceTimeModel→ℝ)
    (F:Cov2) (O:Set SpaceTimeModel) (o:IsOpen O)
    (n:ℕ) (x:SpaceTimeModel) (hx:x∈O) (xr:axisRead 1 x=0)
    (Cf:ContDiffOn ℝ ∞ f O) (Ch2:ContDiffOn ℝ ∞ h2 O) (Ch3:ContDiffOn ℝ ∞ h3 O)
    (D:gncScreenDet (g22 x) (g23 x) (g33 x)≠0)
    (i:Ix4) (hi:i=0∨i=2∨i=3) :
    let g := gncActualRadialMetric f h2 h3 g22 g23 g33
    let w := if i=0 then f else if i=2 then h2 else h3
    (∀a b:Ix4,gncActualTimeFlatOrder O (n+2) (fun z=>g z a b)) →
    (∀a b:Ix4,gncActualTimeFlatOrder O (n+1) (fun z=>F z a b)) →
    (∀z∈O,(g z).det<0) →
    (∀z∈O,ricci g z 1 i=2*emStress g F z 1 i) →
    gncActualRealRadialWord (n+1) (gncActualTimePartial w) x=0 := by
  let g := gncActualRadialMetric f h2 h3 g22 g23 g33
  let w := if i=0 then f else if i=2 then h2 else h3
  dsimp only
  intro A B N EM
  have i1 : i≠1 := by rcases hi with rfl|rfl|rfl <;> decide
  have W : ContDiffOn ℝ ∞ w O := by
    rcases hi with rfl|rfl|rfl <;> first | exact Cf | exact Ch2 | exact Ch3
  have V := gnc_actual_radial_Einstein_kills_next_true_metric_word g F O o n x hx xr i i1 A B N
    (gnc_actual_Gaussian_null_sheet_row_radial_inverse f h2 h3 g22 g23 g33 x xr D) EM
  have R : (fun z=>g z 0 i)=(fun z=>axisRead 1 z*w z) := by
    rcases hi with rfl|rfl|rfl <;> rfl
  have E : EqOn (fun z=>gncActualMetricTimeVariation g z 0 i)
      (fun z=>axisRead 1 z*gncActualTimePartial w z) O := by
    intro z hz
    change chartPartial (fun y=>g y 0 i) z 0=_
    rw [R]
    exact gnc_actual_radial_factor_chart_partial_tangent w z
      ((W.contDiffAt (o.mem_nhds hz)).differentiableAt (by simp)) 0 (by decide)
  have C := gnc_actual_radial_words_congr_on_open _ _ O o E (n+2) hx
  change _=gncActualRealRadialWord (n+2) (fun z=>axisRead 1 z*gncActualTimePartial w z) x at C
  have Wt : ContDiffOn ℝ ∞ (gncActualTimePartial w) O := gnc_actual_smooth_partial_on_open _ O o W 0
  have T := gnc_actual_sheet_radial_position_raises_word_one (gncActualTimePartial w) O o Wt (n+1) x hx xr
  change gncActualRealRadialWord (n+2) (fun z=>axisRead 1 z*gncActualTimePartial w z) x=_ at T
  rw [C,T] at V
  exact (mul_eq_zero.mp V).resolve_left (by positivity)

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_sheet_radial_position_raises_word_one
#print axioms EMClassification.WedgeEdge.gnc_actual_radial_Einstein_kills_next_true_metric_word
#print axioms EMClassification.WedgeEdge.gnc_actual_radial_Einstein_kills_same_shift
