import Mathlib

/-!
# Aircraft safe operation limits

Computable `Float` checks that an aircraft state stays inside declared safe envelopes
for position, velocity, and orientation.

* `LocationVector` / `VelocityVector` / `OrientationVector` hold the three components
  of each aspect of state.
* `Aircraft` bundles location, velocity, and orientation into one state snapshot.
* Limits are closed axis-aligned boxes given as `(min, max)` pairs.
* `isAircraftSafe` is the conjunction of the three envelope predicates.
-/

/-- Position in 3D space (`x`, `y`, `z`). -/
structure PositionVector where
  x : Float
  y : Float
  z : Float

/-- Linear velocity components (`vx`, `vy`, `vz`). -/
structure VelocityVector where
  vx : Float
  vy : Float
  vz : Float

/-- Attitude as Euler angles (`roll`, `pitch`, `yaw`). -/
structure OrientationVector where
  roll : Float
  pitch : Float
  yaw : Float

 structure AircraftDimensions where
  length : Float
  wingspan : Float
  height : Float

/-- Aircraft state: location, velocity, and orientation. -/
structure Aircraft where
  location : PositionVector
  velocity : VelocityVector
  orientation : OrientationVector
  dimensions : AircraftDimensions

/-- True when `aircraft.location` lies in the closed box `[minLoc, maxLoc]`. -/
def withinEnvelope (aircraft : Aircraft) (envelope : PositionVector × PositionVector) : Bool :=
  let (minLoc, maxLoc) := envelope
  aircraft.location.x >= minLoc.x && aircraft.location.x <= maxLoc.x &&
  aircraft.location.y >= minLoc.y && aircraft.location.y <= maxLoc.y &&
  aircraft.location.z >= minLoc.z && aircraft.location.z <= maxLoc.z

/-- True when `aircraft.velocity` lies in the closed box `[minVel, maxVel]`. -/
def withinVelocityLimits (aircraft : Aircraft) (limits : VelocityVector × VelocityVector) : Bool :=
  let (minVel, maxVel) := limits
  aircraft.velocity.vx >= minVel.vx && aircraft.velocity.vx <= maxVel.vx &&
  aircraft.velocity.vy >= minVel.vy && aircraft.velocity.vy <= maxVel.vy &&
  aircraft.velocity.vz >= minVel.vz && aircraft.velocity.vz <= maxVel.vz

/-- True when `aircraft.orientation` lies in the closed box `[minOri, maxOri]`. -/
def withinOrientationLimits (aircraft : Aircraft) (limits : OrientationVector × OrientationVector) : Bool :=
  let (minOri, maxOri) := limits
  aircraft.orientation.roll >= minOri.roll && aircraft.orientation.roll <= maxOri.roll &&
  aircraft.orientation.pitch >= minOri.pitch && aircraft.orientation.pitch <= maxOri.pitch &&
  aircraft.orientation.yaw >= minOri.yaw && aircraft.orientation.yaw <= maxOri.yaw

/-- True when location, velocity, and orientation all stay within their envelopes. -/
def isAircraftSafe (aircraft : Aircraft) (envelope : PositionVector × PositionVector) (velocityLimits : VelocityVector × VelocityVector) (orientationLimits : OrientationVector × OrientationVector) : Bool :=
  withinEnvelope aircraft envelope &&
  withinVelocityLimits aircraft velocityLimits &&
  withinOrientationLimits aircraft orientationLimits
