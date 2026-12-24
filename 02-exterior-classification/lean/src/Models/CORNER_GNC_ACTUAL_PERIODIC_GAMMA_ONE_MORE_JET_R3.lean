import TOD2_CORNER_GNC_ACTUAL_ANGULAR_EINSTEIN_PERIODIC_ZERO_R6

/-! Same original angular Einstein equation closes one actual
Taylor order, on each genuinely periodic Gaussian-null orbit. -/
namespace EMClassification.WedgeEdge
open Set Filter EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem gnc_actual_periodic_physical_radial_word
    (f:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (F:ContDiffOn ℝ ∞ f O) (P:ℝ) (x:SpaceTimeModel) (hx:x∈O)
    (next:x+P • eAxis 0∈O)
    (period:∀z∈O,f (z+P • eAxis 0)=f z) (m:ℕ) :
    gncActualRealRadialWord m f x=gncActualRealRadialWord m f (x+P • eAxis 0) := by
  have X0 : gncRadialAffine x 0=x := by simp [gncRadialAffine]
  have Y0 : gncRadialAffine (x+P • eAxis 0) 0=x+P • eAxis 0 := by simp [gncRadialAffine]
  have Y := gnc_actual_real_radial_word_reads_iteratedDeriv f O o F (x+P • eAxis 0) m 0
    (Y0.symm ▸ next)
  have X := gnc_actual_real_radial_word_reads_iteratedDeriv f O o F x m 0 (X0.symm ▸ hx)
  rw [Y0] at Y
  rw [X0] at X
  have C : Continuous (gncRadialAffine x) := by unfold gncRadialAffine;fun_prop
  have L : ∀ᶠ r in 𝓝 0,gncRadialAffine x r∈O := C.continuousAt (by rw [X0]; exact o.mem_nhds hx)
  have E : (fun r=>f (gncRadialAffine (x+P • eAxis 0) r))=ᶠ[𝓝 0]
      (fun r=>f (gncRadialAffine x r)) := by
    filter_upwards [L] with r hr
    rw [show gncRadialAffine (x+P • eAxis 0) r=gncRadialAffine x r+P • eAxis 0 by
      unfold gncRadialAffine
      abel]
    exact period _ hr
  exact X.trans (E.iteratedDeriv_eq m).symm |>.trans Y.symm

theorem gnc_actual_same_EinsteinMaxwell_angular_time_flat_extension
    (κ:ℝ) (f1 h2 h3 g22 g23 g33:SpaceTimeModel→ℝ)
    (F:Cov2) (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ)
    (X:∀z∈O,gncScreenDet (g22 z) (g23 z) (g33 z)≠0)
    (HF:gncActualTimeFlatOrder O n f1)
    (H2:gncActualTimeFlatOrder O (n+1) h2) (H3:gncActualTimeFlatOrder O (n+1) h3)
    (G22:gncActualTimeFlatOrder O (n+1) g22) (G23:gncActualTimeFlatOrder O (n+1) g23)
    (G33:gncActualTimeFlatOrder O (n+1) g33)
    (i j:Ix4) (hi:gncScreenSlot i) (hj:gncScreenSlot j)
    (W:∀a b:Ix4,gncActualTimeFlatOrder O (n+1) (fun z=>F z a b))
    (P:ℝ) (P0:0<P) (allTime:∀z∈O,∀t:ℝ,z+t • eAxis 0∈O) :
    let g := gncActualRadialMetric (fun z=> -2*κ+axisRead 1 z*f1 z) h2 h3 g22 g23 g33
    let p := fun z=>g z i j
    (∀z∈O,p (z+P • eAxis 0)=p z) →
    (∀ z∈O,(g z).det<0) →
    (∀ z∈O,ricci g z i j=2*emStress g F z i j) →
    gncActualTimeFlatOrder O (n+2) p := by
  let g := gncActualRadialMetric (fun z=> -2*κ+axisRead 1 z*f1 z) h2 h3 g22 g23 g33
  let p := fun z=>g z i j
  dsimp only
  intro periodic Neg EM
  have G : gncActualTimeFlatOrder O (n+1) p := by
    rcases hi with h|h <;> rcases hj with k|k <;> subst i <;> subst j <;>
      first | exact G22 | exact G23 | exact G33
  refine ⟨G.1,?_⟩
  intro x hx xr m hm
  by_cases M:m<n+1
  · exact G.2 x hx xr m M
  have E : m=n+1 := by omega
  subst m
  have H := gnc_actual_angular_top_transport_homogeneous_from_EinsteinMaxwell κ f1 h2 h3
    g22 g23 g33 F O o n X HF H2 H3 G22 G23 G33 i j hi hj W Neg EM
  have L := gnc_actual_periodic_physical_radial_word p O o G.1 P x hx (allTime x hx P) periodic (n+1)
  exact gnc_actual_periodic_sheet_transport_zero_on_true_time_orbit p O o G.1 n x
    (allTime x hx) xr P κ P0 L H

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_periodic_physical_radial_word
#print axioms EMClassification.WedgeEdge.gnc_actual_same_EinsteinMaxwell_angular_time_flat_extension
