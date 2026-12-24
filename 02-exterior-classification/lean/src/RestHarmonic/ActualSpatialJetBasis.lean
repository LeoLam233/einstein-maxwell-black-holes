import integration_tod3.RestActualJointFirstJetLinear

/-! A single finite coordinate index for all three physical
unknowns and their true spatial first jets. Stationarity removes
the time derivative of the metric, rather than retaining a
modelled independent jet at time zero. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Tod4 ChartCovariance
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

abbrev RestPhysicalComponent := Sum (Ix4 × Ix4) Bool
abbrev RestSpatialJetIndex := Ix3 × RestPhysicalComponent

def restSpatializedFirstJet : (RestSpatialJetIndex→ℝ)→ₗ[ℝ]RestJointFirstJet where
  toFun p := ((fun d=>Fin.cases (fun _ _=>0) (fun k a b=>p (k,Sum.inl (a,b))) d),
    ((fun k=>p (k,Sum.inr false)),(fun k=>p (k,Sum.inr true))))
  map_add' p q := by
    apply Prod.ext
    · funext k a b
      refine Fin.cases ?_ (fun l=>?_) k
      · change (0:ℝ)=0+0
        ring
      · rfl
    · rfl
  map_smul' c p := by
    apply Prod.ext
    · funext k a b
      refine Fin.cases ?_ (fun l=>?_) k
      · change (0:ℝ)=c*0
        rw [mul_zero]
      · rfl
    · rfl

def restSpatialJointActualRead (g : Cov2) (u v : SpaceTimeModel→ℝ)
    (z : SpaceTimeModel) (p : RestSpatialJetIndex) : ℝ :=
  Sum.elim (fun a=>restWrittenMetricFirst g z p.1.succ a.1 a.2)
    (fun m=>if m then chartPartial v z p.1.succ else chartPartial u z p.1.succ) p.2

theorem rest_spatial_FirstJet_reads_original_stationary_field
    (g : Cov2) (u v : SpaceTimeModel→ℝ) (z : SpaceTimeModel)
    (stat : ∀ a b,restWrittenMetricFirst g z 0 a b=0) :
    restSpatializedFirstJet (restSpatialJointActualRead g u v z)=restJointActualFirstJet g u v z := by
  apply Prod.ext
  · funext k a b
    refine Fin.cases ?_ (fun l=>?_) k
    · exact (stat a b).symm
    · rfl
  · rfl

def restSpatialJetUnit (j : RestSpatialJetIndex) : RestJointFirstJet :=
  restSpatializedFirstJet (Pi.single j 1)

theorem rest_actual_spatial_jet_sum_of_its_slots (p : RestSpatialJetIndex→ℝ) :
    restSpatializedFirstJet p=∑ j,p j • restSpatialJetUnit j := by
  classical
  have E : (∑ j,p j • Pi.single j (1:ℝ))=p := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    simp [mul_ite]
  calc
    _=restSpatializedFirstJet (∑ j,p j • Pi.single j 1) := congrArg restSpatializedFirstJet E.symm
    _=∑ j,p j • restSpatialJetUnit j := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _=>map_smul restSpatializedFirstJet (p i) _)

theorem rest_actual_bilinear_sum_of_spatial_jet_slots
    (B : RestJetBilinear) (p q : RestSpatialJetIndex→ℝ) :
    B (restSpatializedFirstJet p) (restSpatializedFirstJet q)=
      ∑ i,∑ j,B (restSpatialJetUnit i) (restSpatialJetUnit j)*p i*q j := by
  rw [rest_actual_spatial_jet_sum_of_its_slots p,rest_actual_spatial_jet_sum_of_its_slots q,map_sum B]
  simp only [LinearMap.sum_apply,LinearMap.map_smul,LinearMap.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl (fun i _=>?_ )
  rw [map_sum (B (restSpatialJetUnit i)),Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _=>?_ )
  rw [map_smul,smul_eq_mul]
  ring

#print axioms rest_spatial_FirstJet_reads_original_stationary_field
#print axioms rest_actual_spatial_jet_sum_of_its_slots
#print axioms rest_actual_bilinear_sum_of_spatial_jet_slots
end
end EMClassification.Tod3.RestHarmonic