import TOD2_CORNER_GNC_ACTUAL_SAME_METRIC_AND_FARADAY_FILTRATION_R2

/-! The original coupled Einstein equations advance the metric
filtration after the physical Maxwell screen step, with the
actual same period and actual radial covector. -/
namespace EMClassification.WedgeEdge
open Set Filter Tod4 EMClassification.Tod3.StationaryTransform
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem gnc_actual_time_partial_constant_plus_true_radial_factor
    (v:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (S:ContDiffOn ℝ ∞ v O) (c:ℝ) :
    EqOn (gncActualTimePartial (fun z=>c+axisRead 1 z*v z))
      (gncActualTimePartial (fun z=>axisRead 1 z*v z)) O := by
  intro x X
  let w:=fun z=>axisRead 1 z*v z
  have V : DifferentiableAt ℝ v x := ((S x X).contDiffAt (o.mem_nhds X)).differentiableAt (by simp)
  have W : DifferentiableAt ℝ w x := (axisRead 1).differentiableAt.mul V
  have A := W.hasFDerivAt.const_add c
  change gncActualTimePartial (fun z=>c+w z) x=gncActualTimePartial w x
  unfold gncActualTimePartial chartPartial
  rw [A.fderiv]

set_option maxHeartbeats 1850000 in
theorem gnc_actual_original_Einstein_advances_joint_radial_and_screen_metric
    (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ) (κ P:ℝ) (P0:0<P)
    (f₁ h₂ h₃ p q s:SpaceTimeModel→ℝ) (F:Cov2)
    (FT:gncActualTimeFlatOrder O n f₁)
    (HT₂:gncActualTimeFlatOrder O (n+1) h₂) (HT₃:gncActualTimeFlatOrder O (n+1) h₃)
    (TP:gncActualTimeFlatOrder O (n+1) p) (TQ:gncActualTimeFlatOrder O (n+1) q)
    (TS:gncActualTimeFlatOrder O (n+1) s)
    (Dp:∀x∈O,gncScreenDet (p x) (q x) (s x)≠0)
    (allTime:∀x∈O,∀t:ℝ,x+t • eAxis 0∈O)
    (W:∀i j:Ix4,gncActualTimeFlatOrder O (n+1) (fun z=>F z i j)) :
    let f:=fun z=> -2*κ+axisRead 1 z*f₁ z
    let g:=gncActualRadialMetric f h₂ h₃ p q s
    (∀x∈O,g (x+P • eAxis 0)=g x) →
    (∀x∈O,(g x).det<0) →
    (∀x∈O,∀i j:Ix4,ricci g x i j=2*emStress g F x i j) →
    gncActualTimeFlatOrder O (n+1) f₁ ∧
    gncActualTimeFlatOrder O (n+2) h₂ ∧ gncActualTimeFlatOrder O (n+2) h₃ ∧
    gncActualTimeFlatOrder O (n+2) p ∧ gncActualTimeFlatOrder O (n+2) q ∧
    gncActualTimeFlatOrder O (n+2) s := by
  intro f g PG Neg EM
  have ANG (i j:Ix4) (I:gncScreenSlot i) (J:gncScreenSlot j) :
      gncActualTimeFlatOrder O (n+2) (fun z=>g z i j) :=
    gnc_actual_same_EinsteinMaxwell_angular_time_flat_extension κ f₁ h₂ h₃ p q s F O o n Dp FT HT₂ HT₃
      TP TQ TS i j I J W P P0 allTime
      (fun z Zr=>congrArg (fun M:GMat=>M i j) (PG z Zr)) Neg (fun z Zr=>EM z Zr i j)
  have Pn : gncActualTimeFlatOrder O (n+2) p := ANG 2 2 (Or.inl rfl) (Or.inl rfl)
  have Qn : gncActualTimeFlatOrder O (n+2) q := ANG 2 3 (Or.inl rfl) (Or.inr rfl)
  have Sn : gncActualTimeFlatOrder O (n+2) s := ANG 3 3 (Or.inr rfl) (Or.inr rfl)
  have GT : ∀i j:Ix4,gncActualTimeFlatOrder O (n+2) (fun z=>g z i j) :=
    gnc_actual_same_Gaussian_metric_complete_filtration O o n κ f₁ h₂ h₃ p q s FT HT₂ HT₃ Pn Qn Sn
  have Fs : ContDiffOn ℝ ∞ f O := contDiffOn_const.add (((axisRead 1).contDiff.contDiffOn).mul FT.1)
  have R (i:Ix4) (I:i=0∨i=2∨i=3) (x:SpaceTimeModel) (X:x∈O) (r:axisRead 1 x=0) :
      gncActualDotJet (n+1) (if i=0 then f else if i=2 then h₂ else h₃) x=0 :=
    gnc_actual_radial_Einstein_kills_same_shift f h₂ h₃ p q s F O o n x X r Fs HT₂.1 HT₃.1
      (Dp x X) i I GT W Neg (fun z Zr=>EM z Zr 1 i)
  refine ⟨⟨FT.1,?_⟩,⟨HT₂.1,?_⟩,⟨HT₃.1,?_⟩,Pn,Qn,Sn⟩
  · apply gnc_actual_real_sheet_filtration_extend_one _ _ n FT.2
    intro x X r
    have K : gncActualDotJet (n+1) f x=0 := by simpa only [ite_true] using R 0 (Or.inl rfl) x X r
    have D := gnc_actual_radial_words_congr_on_open _ _ O o
      (gnc_actual_time_partial_constant_plus_true_radial_factor f₁ O o FT.1 (-2*κ)) (n+1) X
    change gncActualDotJet (n+1) f x=
      gncActualDotJet (n+1) (fun z=>axisRead 1 z*f₁ z) x at D
    have H := (D.symm.trans K)
    rw [gnc_actual_dot_jet_radial_position f₁ O o FT.1 n x X r] at H
    exact (mul_eq_zero.mp H).resolve_left (by positivity)
  · apply gnc_actual_real_sheet_filtration_extend_one _ _ (n+1) HT₂.2
    intro x X r
    change gncActualDotJet (n+1) h₂ x=0
    simpa only [Fin.reduceEq,ite_false,ite_true] using R 2 (Or.inr (Or.inl rfl)) x X r
  · apply gnc_actual_real_sheet_filtration_extend_one _ _ (n+1) HT₃.2
    intro x X r
    change gncActualDotJet (n+1) h₃ x=0
    simpa only [Fin.reduceEq,ite_false,ite_true] using R 3 (Or.inr (Or.inr rfl)) x X r

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_time_partial_constant_plus_true_radial_factor
#print axioms EMClassification.WedgeEdge.gnc_actual_original_Einstein_advances_joint_radial_and_screen_metric

