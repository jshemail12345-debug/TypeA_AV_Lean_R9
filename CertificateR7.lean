import AVCheck.CertificateR6
import AVCheck.ActualCanonicalEpsilonFamily
import AVCheck.ActualEpsilonBounds
import AVCheck.ActualEpsilonEndpoint
import AVCheck.ActualEpsilonFlux
import AVCheck.ActualEpsilonGlobal
import AVCheck.ActualEpsilonMotion
import AVCheck.ActualExchangeGlobalLimit
import AVCheck.ActualExchangePhase
import AVCheck.ActualFixedPunctureTransport
import AVCheck.ActualGrowingCellLimit
import AVCheck.ActualMovingChartBounds
import AVCheck.ActualMovingChartIntegral
import AVCheck.ActualMovingFlux
import AVCheck.ActualMovingGlobalODE
import AVCheck.ActualStraightJoins
import AVCheck.ActualStraightMotion
import AVCheck.ActualStraightOcc
import AVCheck.ActualStraightPhase
import AVCheck.ActualSurvivingCellLimit

/-! R7: actual positive growth and fixed-endpoint epsilon transport,
straight-stage transport/joins, actual exchange decomposition and
geometric phase comparison. This is not yet an unconditional final
HighPeriodSystem construction: stage seam and per-cell endpoint
instances are explicitly remaining. -/
