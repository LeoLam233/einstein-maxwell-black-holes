import integration_tod3.StationaryActualConnectionDivergence
import integration_tod3.StationaryRicciConnectionGerm

/-! Assembly in a single written chart. It differentiates the
actual stationary angle connection germ, and the two real pieces
C and E give one true covariance and one true trace, not an
abstract tensor field with a prescribed Ricci variation. -/
namespace EMClassification.Tod3.StationaryRicci
open Filter Tod4
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actual_stationaryCField_reads_mixedConnection
    (g : Cov2) (ζ : SpaceTimeModel→Cov) (x : SpaceTimeModel)
    (H : MetricConnectionAt g x) (hInv : IsUnit (g x).det) :
    stationaryCField g ζ x=mixedConnection (fun i j=>((g x)⁻¹) i j) (writtenStationaryY g x)
      (ζ x) (writtenStationaryGradY g x) (writtenZetaGrad g ζ x) := by
  let G : Cov₂ := fun i j=>((g x)⁻¹) i j
  let Z := writtenZetaGrad g ζ x
  let Y := writtenStationaryGradY g x
  let B := writtenZetaExterior ζ
  have liftY : (fun i b=>raise G (Y b) i)=writtenStationaryGradT g x :=
    funext (fun i=>funext (fun b=>(actual_writtenStationaryGradT_raises g x H hInv i b).symm))
  have liftB : (fun i b=>raise G (exd Z b) i)=(fun i b=>actualMixedForm g B x i b) := by
    funext i b
    change (∑ a,G i a*exd Z b a)=∑ a,G i a*B x b a
    apply Finset.sum_congr rfl; intro k _
    rw [show B x b k=exd Z b k from actual_writtenZetaExterior_is_covariant g ζ x H b k]
  funext a b c
  rw [actual_rank_connection_shape G Y Z (writtenStationaryY g x) (ζ x) stationTime a b c
    (actual_stationaryLowerTime_raises g x H hInv),liftY,liftB]
  rfl

theorem actual_stationaryEField_reads_conformalConnection
    (g : Cov2) (σ : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (hInv : IsUnit (g x).det) :
    stationaryEField g σ x=conformalConnectionSlot (fun i j=>((g x)⁻¹) i j)
      (writtenMatrix g x) (scalarOne σ x) := by
  funext a b c
  rw [actual_conformalConnection_kronecker g x hInv]
  unfold stationaryEField conformalDeltaSlot connectionIdentity
  have h : scalarGradRaised g σ x a=raise (fun i j=>((g x)⁻¹) i j) (scalarOne σ x) a := rfl
  rw [h]
  unfold writtenMatrix
  by_cases ab : a=b <;> by_cases ac : a=c <;> simp [ab,ac,mul_comm]

theorem actual_connectionAngle_true_split_germ
    (g : ℝ→Cov2) (θ : ℝ) (ζ : SpaceTimeModel→Cov) (σ : SpaceTimeModel→ℝ)
    (x : SpaceTimeModel)
    (data : ∀ᶠ y in 𝓝 x, MetricConnectionAt (g θ) y ∧ IsUnit (g θ y).det ∧
      (∀ i j,DifferentiableAt ℝ (fun u=>g θ u i j) y) ∧ DifferentiableAt ℝ σ y ∧
      (∀ i,DifferentiableAt ℝ (fun u=>ζ u i) y) ∧
      (∀ i j,writtenStationaryGradY (g θ) y i j= -writtenStationaryGradY (g θ) y j i) ∧
      (∀ᶠ z in 𝓝 y,∀ i j,metricAnglePerturbation g θ z i j=
         writtenRankMetric (g θ) σ (writtenStationaryY (g θ)) ζ z i j)) :
    ∀ᶠ y in 𝓝 x,∀ a b c,covariantProductionConnectionAngle g θ y a b c=
      stationaryCField (g θ) ζ y a b c+stationaryEField (g θ) σ y a b c := by
  filter_upwards [data] with y hy
  obtain ⟨H,hi,hg,hσ,hζ,hK,hrank⟩ := hy
  intro a b c
  have hv := actual_angle_connection_rank_split g θ y σ (writtenStationaryY (g θ)) ζ a b c
    hg hσ (fun i=>hg 0 i) hζ hrank (actual_writtenCovDMetric_zero (g θ) y H) hK
  change covariantProductionConnectionAngle g θ y a b c=
    mixedConnection (fun i j=>((g θ y)⁻¹) i j) (writtenStationaryY (g θ) y)
      (ζ y) (writtenStationaryGradY (g θ) y) (writtenZetaGrad (g θ) ζ y) a b c+
      conformalConnectionSlot (fun i j=>((g θ y)⁻¹) i j) (writtenMatrix (g θ) y) (scalarOne σ y) a b c at hv
  rw [←actual_stationaryCField_reads_mixedConnection (g θ) ζ y H hi,
    ←actual_stationaryEField_reads_conformalConnection (g θ) σ y hi] at hv
  exact hv

theorem actual_connectionAngle_trace_reads_normalization
    (g : ℝ→Cov2) (θ : ℝ) (ζ : SpaceTimeModel→Cov) (σ : SpaceTimeModel→ℝ)
    (x : SpaceTimeModel)
    (hSplit : ∀ᶠ y in 𝓝 x,∀ a b c,covariantProductionConnectionAngle g θ y a b c=
      stationaryCField (g θ) ζ y a b c+stationaryEField (g θ) σ y a b c)
    (data : ∀ᶠ y in 𝓝 x,MetricConnectionAt (g θ) y ∧ IsUnit (g θ y).det ∧
      (∀ i j,writtenStationaryGradY (g θ) y i j= -writtenStationaryGradY (g θ) y j i) ∧
      ((fun u=>ζ u 0)=ᶠ[𝓝 y] fun u=> -σ u)) :
    ∀ᶠ y in 𝓝 x,connectionTrace (covariantProductionConnectionAngle g θ y)=scalarOne σ y := by
  filter_upwards [hSplit,data] with y hsplit hy
  obtain ⟨H,hI,hK,hN⟩ := hy
  funext c
  have eC := actual_stationaryCField_reads_mixedConnection (g θ) ζ y H hI
  have eE := actual_stationaryEField_reads_conformalConnection (g θ) σ y hI
  have hc := actual_ZetaGrad_mixed_trace (g θ) ζ σ y H hI hK hN c
  have he := actual_conformalConnection_trace_kronecker (g θ) y H hI (scalarOne σ y) c
  rw [←eC] at hc
  rw [←eE] at he
  change (∑ i,covariantProductionConnectionAngle g θ y i i c)=scalarOne σ y c
  simp only [hsplit,Finset.sum_add_distrib]
  change connectionTrace (stationaryCField (g θ) ζ y) c+
    connectionTrace (stationaryEField (g θ) σ y) c=scalarOne σ y c
  rw [hc,he]
  unfold scalarOne
  ring

theorem actual_covConnection_trace_of_scalar
    (g : Cov2) (J : SpaceTimeModel→Conn) (σ : SpaceTimeModel→ℝ)
    (x : SpaceTimeModel) (b c : I)
    (hTrace : ∀ᶠ y in 𝓝 x,connectionTrace (J y)=scalarOne σ y)
    (hSym : ∀ᶠ y in 𝓝 x,∀ a i j,J y a i j=J y a j i)
    (hDiff : ∀ a i j,DifferentiableAt ℝ (fun y=>J y a i j) x) :
    (∑ i,covDConnection (writtenGamma g x) (J x) (chartConnJet J x) c i b i)=
      covDOne (writtenGamma g x) (scalarOne σ x) (chartOnePartial (scalarOne σ) x) c b := by
  have E0 : (fun a i j=>J x a j i)=J x := by
    funext a i j
    exact hSym.self_of_nhds a j i
  have E1 : (fun d a i j=>chartConnJet J x d a j i)=chartConnJet J x := by
    funext d a i j
    have e : (fun y=>J y a j i)=ᶠ[𝓝 x] (fun y=>J y a i j) := hSym.mono (fun _ h=>h a j i)
    unfold chartConnJet chartPartial
    rw [e.fderiv_eq]
  have hSwap (i : I) :
    covDConnection (writtenGamma g x) (J x) (chartConnJet J x) c i b i=
    covDConnection (writtenGamma g x) (J x) (chartConnJet J x) c i i b := by
    have e := actual_covDConnection_lower_slots_swap (writtenGamma g x) (J x) (chartConnJet J x) c i i b
    rw [E0,E1] at e
    exact e.symm
  simp only [hSwap,actual_covDConnection_trace,hTrace.self_of_nhds]
  have hDiffTrace := actual_partial_fun_sum (fun i y=>J y i i b) x c (fun i=>hDiff i i b)
  have htr : (fun u=>connectionTrace (J u) b)=ᶠ[𝓝 x] (fun u=>scalarOne σ u b) :=
    hTrace.mono (fun _ p=>congrFun p b)
  change (∑ i,chartConnJet J x c i i b)-(∑ k,writtenGamma g x k c b*scalarOne σ x k)=_
  change chartPartial (fun y=>connectionTrace (J y) b) x c=(∑ i,chartConnJet J x c i i b) at hDiffTrace
  rw [←hDiffTrace]
  unfold covDOne chartOnePartial chartPartial
  rw [htr.fderiv_eq]

theorem actual_covariant_divergence_add_germ
    (Γ : Conn) (J C E : SpaceTimeModel→Conn) (x : SpaceTimeModel) (b c : I)
    (hSplit : ∀ᶠ y in 𝓝 x,∀ a i j,J y a i j=C y a i j+E y a i j)
    (hC : ∀ a i j,DifferentiableAt ℝ (fun y=>C y a i j) x)
    (hE : ∀ a i j,DifferentiableAt ℝ (fun y=>E y a i j) x) :
    (∑ i,covDConnection Γ (J x) (chartConnJet J x) i i b c)=
      (∑ i,covDConnection Γ (C x) (chartConnJet C x) i i b c)+
      (∑ i,covDConnection Γ (E x) (chartConnJet E x) i i b c) := by
  have e0 : J x=(fun a b c=>C x a b c+E x a b c) := by funext a b c; exact hSplit.self_of_nhds a b c
  have e1 : chartConnJet J x=(fun d a b c=>chartConnJet C x d a b c+chartConnJet E x d a b c) := by
    funext d a b c
    have h : (fun u=>J u a b c)=ᶠ[𝓝 x] (fun u=>C u a b c+E u a b c) := hSplit.mono (fun _ hu=>hu a b c)
    have he : chartPartial (fun u=>J u a b c) x d=chartPartial (fun u=>C u a b c+E u a b c) x d := by
      unfold chartPartial
      rw [h.fderiv_eq]
    exact he.trans (actual_written_partial_add (fun y=>C y a b c) (fun y=>E y a b c) x d
      (hC a b c) (hE a b c))
  rw [e0,e1]
  simp only [actual_covDConnection_add,Finset.sum_add_distrib]

#print axioms actual_connectionAngle_true_split_germ
#print axioms actual_connectionAngle_trace_reads_normalization
#print axioms actual_covConnection_trace_of_scalar
#print axioms actual_covariant_divergence_add_germ
end
end EMClassification.Tod3.StationaryRicci

