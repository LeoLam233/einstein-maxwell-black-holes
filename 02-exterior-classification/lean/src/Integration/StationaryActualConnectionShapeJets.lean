import integration_tod3.StationaryActualZetaChart
import integration_tod3.StationaryActualConformalChart

/-! Differentiate the actual fields of the Levi-Civita variation,
not a collection of chosen one-point jets. These two receivers
produce the exact covariant divergences used in the angular Ricci
calculation. -/
namespace EMClassification.Tod3.StationaryRicci
open Filter Tod4
open scoped BigOperators Topology ContDiff
noncomputable section

def chartConnJet (C : SpaceTimeModel→Conn) (x : SpaceTimeModel) : ConnJet :=
  fun d a b c=>chartPartial (fun y=>C y a b c) x d

def chartPairJet (S : SpaceTimeModel→Cov₂) (x : SpaceTimeModel) : I→Cov₂ :=
  fun d a b=>chartPartial (fun y=>S y a b) x d

def stationaryCField (g : Cov2) (ζ : SpaceTimeModel→Cov) (x : SpaceTimeModel) : Conn :=
  mixedShape (vectorTensorSlot stationTime (writtenZetaSymmetricGrad g ζ x))
    (endomorphismOneSlot (writtenStationaryGradT g x) (ζ x))
    (endomorphismOneSlot (fun i b=>actualMixedForm g (writtenZetaExterior ζ) x i b)
      (writtenStationaryY g x))

def stationaryEField (g : Cov2) (σ : SpaceTimeModel→ℝ) (x : SpaceTimeModel) : Conn :=
  fun a b c=>(connectionIdentity a b*scalarOne σ x c+connectionIdentity a c*scalarOne σ x b-
    scalarGradRaised g σ x a*g x b c)/2

theorem actual_partial_const_mul (u : ℝ) (f : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (d : I)
    (hf : DifferentiableAt ℝ f x) :
    chartPartial (fun y=>u*f y) x d=u*chartPartial f x d := by
  have hc : DifferentiableAt ℝ (fun _ : SpaceTimeModel=>u) x := differentiableAt_const _
  rw [actual_written_partial_mul (fun _=>u) f x d hc hf]
  simp [chartPartial]

theorem actual_partial_sub (f h : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (d : I)
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    chartPartial (fun y=>f y-h y) x d=chartPartial f x d-chartPartial h x d := by
  change (fderiv ℝ (f-h) x) (eAxis d)=_
  rw [(hf.hasFDerivAt.sub hh.hasFDerivAt).fderiv]
  rfl

theorem actual_partial_div_const (f : SpaceTimeModel→ℝ) (c : ℝ) (x : SpaceTimeModel) (d : I)
    (hf : DifferentiableAt ℝ f x) :
    chartPartial (fun y=>f y/c) x d=chartPartial f x d/c := by
  rw [show (fun y=>f y/c)=(fun y=>c⁻¹*f y) from funext (fun u=>by rw [div_eq_mul_inv,mul_comm])]
  rw [actual_partial_const_mul _ _ x d hf]
  ring

theorem actual_written_stationaryE_connection_jet
    (g : Cov2) (σ : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (d a b c : I)
    (hg : MetricJetAt g x) (hσ : ContDiffAt ℝ 2 σ x)
    (hdU : ∀ j,DifferentiableAt ℝ (fun u=>scalarGradRaised g σ u j) x) :
    chartConnJet (stationaryEField g σ) x d a b c =
      (connectionIdentity a b*chartOnePartial (scalarOne σ) x d c+
        connectionIdentity a c*chartOnePartial (scalarOne σ) x d b-
        (chartOnePartial (scalarGradRaised g σ) x d a*g x b c+
          scalarGradRaised g σ x a*writtenPartialMatrix g x d b c))/2 := by
  let v := scalarOne σ
  let u := scalarGradRaised g σ
  let f : SpaceTimeModel→ℝ := fun y=>connectionIdentity a b*v y c
  let k : SpaceTimeModel→ℝ := fun y=>connectionIdentity a c*v y b
  let z : SpaceTimeModel→ℝ := fun y=>u y a*g y b c
  have vf (i : I) : DifferentiableAt ℝ (fun y=>v y i) x :=
    (actual_partial_scalarOne σ x hσ d i).differentiableAt
  have hcf : DifferentiableAt ℝ (fun _ : SpaceTimeModel=>connectionIdentity a b) x := differentiableAt_const _
  have hck : DifferentiableAt ℝ (fun _ : SpaceTimeModel=>connectionIdentity a c) x := differentiableAt_const _
  have hf : DifferentiableAt ℝ f x := hcf.mul (vf c)
  have hk : DifferentiableAt ℝ k x := hck.mul (vf b)
  have hz : DifferentiableAt ℝ z x := (hdU a).mul (hg b c)
  change chartPartial (fun y=>(f y+k y-z y)/2) x d=_
  rw [actual_partial_div_const (fun y=>f y+k y-z y) 2 x d ((hf.add hk).sub hz),
    actual_partial_sub (fun y=>f y+k y) z x d (hf.add hk) hz,actual_written_partial_add f k x d hf hk]
  unfold f k z
  rw [actual_partial_const_mul _ _ x d (vf c),actual_partial_const_mul _ _ x d (vf b),
    actual_written_partial_mul _ _ x d (hdU a) (hg b c)]
  rfl

theorem actual_written_stationaryC_connection_jet
    (g : Cov2) (ζ : SpaceTimeModel→Cov) (x : SpaceTimeModel) (d a b c : I)
    (dhY : ∀ i,DifferentiableAt ℝ (fun u=>writtenStationaryY g u i) x)
    (dhζ : ∀ i,DifferentiableAt ℝ (fun u=>ζ u i) x)
    (dhS : ∀ i j,DifferentiableAt ℝ (fun u=>writtenZetaSymmetricGrad g ζ u i j) x)
    (dhT : ∀ i j,DifferentiableAt ℝ (fun u=>writtenStationaryGradT g u i j) x)
    (dhB : ∀ i j,DifferentiableAt ℝ (fun u=>actualMixedForm g (writtenZetaExterior ζ) u i j) x) :
    chartConnJet (stationaryCField g ζ) x d a b c =
      mixedShapeJet (vectorTensorJet stationTime (fun _ _=>0)
        (writtenZetaSymmetricGrad g ζ x) (chartPairJet (writtenZetaSymmetricGrad g ζ) x))
      (endomorphismOneJet (writtenStationaryGradT g x) (chartPairJet (writtenStationaryGradT g) x)
        (ζ x) (chartOnePartial ζ x))
      (endomorphismOneJet (fun i j=>actualMixedForm g (writtenZetaExterior ζ) x i j)
        (chartPairJet (fun u i j=>actualMixedForm g (writtenZetaExterior ζ) u i j) x)
        (writtenStationaryY g x) (chartOnePartial (writtenStationaryY g) x)) d a b c := by
  let T := writtenStationaryGradT g
  let B : SpaceTimeModel→Cov₂ := fun u i j=>actualMixedForm g (writtenZetaExterior ζ) u i j
  let Y := writtenStationaryY g
  let S := writtenZetaSymmetricGrad g ζ
  let M : SpaceTimeModel→ℝ := fun u=>stationTime a*S u b c
  let P (i j : I) : SpaceTimeModel→ℝ := fun u=>T u a i*ζ u j
  let R (i j : I) : SpaceTimeModel→ℝ := fun u=>B u a i*Y u j
  have mC : DifferentiableAt ℝ (fun _ : SpaceTimeModel=>stationTime a) x := differentiableAt_const _
  have mD : DifferentiableAt ℝ M x := mC.mul (dhS b c)
  have pD (i j : I) : DifferentiableAt ℝ (P i j) x := (dhT a i).mul (dhζ j)
  have rD (i j : I) : DifferentiableAt ℝ (R i j) x := (dhB a i).mul (dhY j)
  have hAdd : DifferentiableAt ℝ (fun y=>R b c y+R c b y) x := (rD b c).add (rD c b)
  have divD : DifferentiableAt ℝ (fun y=>(R b c y+R c b y)/2) x := by
    have hConst : DifferentiableAt ℝ (fun _ : SpaceTimeModel=>(2:ℝ)⁻¹) x := differentiableAt_const _
    have HH : DifferentiableAt ℝ ((fun y=>R b c y+R c b y)*(fun _=>((2:ℝ)⁻¹))) x := hAdd.mul hConst
    have eq : (fun y=>((R b c y+R c b y)/2))=((fun y=>R b c y+R c b y)*(fun _=>((2:ℝ)⁻¹))) :=
      funext (fun _=>div_eq_mul_inv _ _)
    rwa [eq]
  change chartPartial (fun y=>M y+P b c y+P c b y+(R b c y+R c b y)/2) x d=_
  rw [actual_written_partial_add (fun y=>M y+P b c y+P c b y) (fun y=>(R b c y+R c b y)/2)
      x d ((mD.add (pD b c)).add (pD c b)) divD,
    actual_written_partial_add (fun y=>M y+P b c y) (P c b) x d (mD.add (pD b c)) (pD c b),
    actual_written_partial_add M (P b c) x d mD (pD b c),
    actual_partial_div_const (fun y=>R b c y+R c b y) 2 x d ((rD b c).add (rD c b)),
    actual_written_partial_add (R b c) (R c b) x d (rD b c) (rD c b)]
  have hp (i j : I) := actual_written_partial_mul (fun y=>T y a i) (fun y=>ζ y j) x d (dhT a i) (dhζ j)
  have hr (i j : I) := actual_written_partial_mul (fun y=>B y a i) (fun y=>Y y j) x d (dhB a i) (dhY j)
  unfold M P R
  rw [actual_partial_const_mul _ _ x d (dhS b c),hp,hp,hr,hr]
  simp only [mixedShapeJet,vectorTensorJet,endomorphismOneJet,zero_mul,zero_add,chartPairJet,chartOnePartial]
  rfl

#print axioms actual_written_stationaryE_connection_jet
#print axioms actual_written_stationaryC_connection_jet
end
end EMClassification.Tod3.StationaryRicci

