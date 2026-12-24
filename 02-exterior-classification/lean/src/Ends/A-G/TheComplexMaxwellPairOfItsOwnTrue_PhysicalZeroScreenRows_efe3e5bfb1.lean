import TOD2_CORNER_GNC_ACTUAL_ORIGINAL_PERIODIC_ALL_RADIAL_JETS_R2
import TOD2_NORM_ACTUAL_EINSTEINMAXWELL_OPEN_GERM_R3
import TOD2_REALIZATION_ORIGINAL_PHYSICAL_EQUATION_CONTINUITY_R4
import integration_tod3.StationaryActualWrittenSelfDual
open Set Filter Function Topology
open scoped Manifold ContDiff Topology
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4 Tod3.StationaryTransform WedgeEdge
noncomputable section
set_option maxHeartbeats 0

/-- All Maxwell premises of the original radial induction are consequences
of the two real equations in the SAME four-dimensional source. The pair
is formed with this GNC metric's own Hodge star, not an independent
Maxwell solution or an arbitrarily extended dual. Axial vanishing of the
imaginary part is computed in the actual not-necessarily-orthonormal screen. -/
theorem the_two_original_electrovac_exterior_equations_and_the_actual_Faraday_null_rows_fill_every_Maxwell_input_for_the_same_physical_periodic_radial_induction
    (W:Set SpaceTimeModel)(wo:IsOpen W)(κ T:ℝ)(f₁ h₂ h₃ p q s:SpaceTimeModel→ℝ)(F g:Cov2)
    (smooth:∀i j,ContDiffOn ℝ ∞ (fun z=>g z i j) W)
    (fs:∀i j,ContDiffOn ℝ ∞ (fun z=>F z i j) W)
    (real:∀z∈W,(g z).det<0 ∧ EinsteinMaxwellAt g F z)
    (time:∀z∈W,z+T • eAxis 0∈W)
    (period:∀z∈W,g (z+T • eAxis 0)=g z ∧ F (z+T • eAxis 0)=F z)
    (sk:∀z∈W,∀i j,F z j i= -F z i j)
    (dp:∀z∈W,0<gncScreenDet (p z) (q z) (s z))
    (zero:∀z∈W,axisRead 1 z=0→F z 0 2=0 ∧ F z 0 3=0):
    let G:=gncActualRadialMetric (fun z=> -2*κ+axisRead 1 z*f₁ z) h₂ h₃ p q s
    let Z:=gncOriginalWrittenGNCComplexPair κ f₁ h₂ h₃ p q s F
    EqOn G g W→
      (∀z∈W,(G z).det<0 ∧ EinsteinMaxwellAt G F z) ∧
      (∀z∈W,skew (Z z)) ∧ (∀i j,ContDiffOn ℝ ∞ (fun z=>Z z i j) W) ∧
      (∀z∈W,dTwo (dChartTwo Z z)=0) ∧
      (∀z∈W,G (z+T • eAxis 0)=G z ∧ Z (z+T • eAxis 0)=Z z) ∧
      ∀z∈W,axisRead 1 z=0→∀i:Fin 2,Z z 0 (gncOriginalScreenAxis i)=0:=by
  intro G Z repr
  let Hs:=hodgeTwo G F
  have eq(z)(hz:z∈W):(G z).det<0 ∧ EinsteinMaxwellAt G F z:=
    ⟨(repr hz).symm ▸ (real z hz).1,
      (norm_actual_EinsteinMaxwellAt_congr_same_open_tensor_germs W wo G F g F repr (fun _ _=>rfl) z hz).mpr (real z hz).2⟩
  have hodge(z)(i j:Ix4):physicalPointDual (G z) (F z) 1 i j=Hs z i j:=by
    simpa only [one_mul] using physicalPointDual_eq_coord G F z (1:ℝ) i j
  have pair(z)(i j:Ix4):Z z i j=(F z i j:ℂ)+Complex.I*(Hs z i j:ℂ):=by
    change (F z i j:ℂ)+Complex.I*(physicalPointDual (G z) (F z) 1 i j:ℂ)=_
    rw [hodge]
  have R:readRealTwo Z=F:=by
    funext z;ext i j;change (Z z i j).re=F z i j;rw [pair];simp
  have Im:readImagTwo Z=Hs:=by
    funext z;ext i j;change (Z z i j).im=Hs z i j;rw [pair];simp
  have gc(z)(hz:z∈W)(i j:Ix4):ContDiffAt ℝ ∞ (fun y=>G y i j) z:=by
    have equiv:(fun y=>G y i j)=ᶠ[𝓝 z]fun y=>g y i j:=by
      filter_upwards [wo.mem_nhds hz] with y hy
      exact congrArg (fun B:Matrix Ix4 Ix4 ℝ=>B i j) (repr hy)
    exact (((smooth i j) z hz).contDiffAt (wo.mem_nhds hz)).congr_of_eventuallyEq equiv
  have field(z)(hz:z∈W)(i j:Ix4):ContDiffAt ℝ ∞ (fun y=>F y i j) z:=
    ((fs i j) z hz).contDiffAt (wo.mem_nhds hz)
  have zreg(z)(hz:z∈W)(i j:Ix4):ContDiffAt ℝ ∞ (fun y=>Z y i j) z:=by
    let Gd:=ConverseGlue.converse_actual_hodge_Faraday_smooth G F z (gc z hz) (eq z hz).1 (field z hz) i j
    have a:=Complex.ofRealCLM.contDiff.contDiffAt.comp z (field z hz i j)
    have b:=Complex.ofRealCLM.contDiff.contDiffAt.comp z Gd
    exact (a.add (contDiffAt_const.mul b)).congr_of_eventuallyEq (Eventually.of_forall (fun y=>pair y i j))
  refine ⟨eq,?_,fun i j z hz=>(zreg z hz i j).contDiffWithinAt,?_,?_,?_⟩
  · intro z hz i j
    have hs:Hs z i j= -Hs z j i:=congrArg (fun B:Matrix Ix4 Ix4 ℝ=>B j i) (Tod3.ChartCovariance.actual_hodge_chartMatrix_skew G F z)
    rw [pair,pair,sk z hz j i,hs,Complex.ofReal_neg,Complex.ofReal_neg];ring
  · intro z hz
    apply actual_complex_closed_of_Maxwell_dual G Z z (fun i j=>(zreg z hz i j).differentiableAt (by decide))
    · rw [R,Im];exact Eventually.of_forall (fun _=>rfl)
    · rw [R];exact (eq z hz).2.2.1
    · rw [R];exact (eq z hz).2.2.2
  · intro z hz
    have gp:G (z+T • eAxis 0)=G z:=(repr (time z hz)).trans ((period z hz).1.trans (repr hz).symm)
    have fp:= (period z hz).2
    refine ⟨gp,?_⟩
    change complexPhysicalPair (F (z+T • eAxis 0)) (physicalPointDual (G (z+T • eAxis 0)) (F (z+T • eAxis 0)) 1)=_
    rw [gp,fp];rfl
  · intro z hz zr i
    have row:G z=gncMetricMat 0 0 0 (p z) (q z) (s z):=by
      change gncMetricMat (axisRead 1 z*_) (axisRead 1 z*_) (axisRead 1 z*_) _ _ _=_
      simp only [zr,zero_mul]
    have hd:=gnc_actual_written_null_physical_Hodge_reads_screen (p z) (q z) (s z) (dp z hz) (F z) (sk z hz)
    obtain ⟨_,_,hd₂,hd₃,_⟩:=hd
    obtain ⟨f₂,f₃⟩:=zero z hz zr
    have a:physicalPointDual (G z) (F z) 1 0 2=0:=by
      rw [row,hd₂];simp [gncNullCutStar,f₂,f₃]
    have b:physicalPointDual (G z) (F z) 1 0 3=0:=by
      rw [row,hd₃];simp [gncNullCutStar,f₂,f₃]
    have h₂':Hs z 0 2=0:=(hodge z 0 2).symm.trans a
    have h₃':Hs z 0 3=0:=(hodge z 0 3).symm.trans b
    fin_cases i <;> simp only [gncOriginalScreenAxis] <;>
      first | simpa [pair,f₂,h₂'] | simpa [pair,f₃,h₃']

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_two_original_electrovac_exterior_equations_and_the_actual_Faraday_null_rows_fill_every_Maxwell_input_for_the_same_physical_periodic_radial_induction
